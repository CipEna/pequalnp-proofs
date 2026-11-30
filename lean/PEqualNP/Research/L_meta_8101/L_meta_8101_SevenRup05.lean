import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup04

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10225 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 36 ∨ v 29 ∨ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b43 : v 43 := u7x0 (d10223 v h) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b47 : v 47 := u9x0 (d10224 v h) (neg2 b61) (neg2 b36) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u5x2 h.g25.c4292 (neg2 b77) b49 b48 (neg2 b70)
  have b69 : v 69 := u5x4 h.g16.c3154 (neg2 b78) b29 (neg2 b54) (neg2 b61)
  have b90 : v 90 := u5x4 h.g29.c4873 (neg2 b61) b29 b76 (neg2 b78)
  exact u4x4 h.g22.c3959 (neg2 b90) b41 b56 (neg2 b69)

theorem d10226 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 6 ∨ v 29 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x0 (d10222 v h) b41 b7 (neg2 b1)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b43 : v 43 := u7x0 (d10223 v h) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b34 : v 34 := u4x2 h.g45.c8055 (neg2 b70) b48 b41
  have b61 : ¬ v 61 := u7x0 (d10225 v h) (neg2 b36) b29 b48 b41 b7 (neg2 b70)
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  exact u4x4 h.g42.c7569 (neg2 b70) b47 b33 b40

theorem d10227 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 61 ∨ v 57 ∨ v 36 ∨ v 29 ∨ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b85 : ¬ v 85 := u4x3 h.g29.c4895 (neg2 b61) b29 b36
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b69 : ¬ v 69 := u8x0 (d10037 v h) b41 b29 b48 b82 b57 b7 b36
  have b55 : ¬ v 55 := u5x0 h.g43.c7815 b41 b75 b82 b48
  exact u5x5 h.g16.c3145 (neg2 b78) b29 b55 (neg2 b61) b69

theorem d10228 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 62 ∨ ¬ v 78 ∨ ¬ v 61 ∨ v 5 ∨ v 36 ∨ v 29 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u4x3 h.g29.c4895 (neg2 b61) b29 b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b55 : v 55 := u5x2 h.g16.c3145 (neg2 b78) b29 (neg2 b61) b69
  exact u4x4 h.g44.c7821 (neg2 b55) b41 b75 b48

theorem d10229 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 78 ∨ ¬ v 90 ∨ ¬ v 61 ∨ v 29 ∨ v 48 ∨ v 41 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u5x2 h.g25.c4292 (neg2 b77) b49 b48 (neg2 b70)
  have b69 : v 69 := u5x4 h.g16.c3154 (neg2 b78) b29 (neg2 b54) (neg2 b61)
  exact u4x4 h.g22.c3959 (neg2 b90) b41 b56 (neg2 b69)

theorem d10230 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 36 ∨ v 29 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x0 (d10222 v h) b41 b7 (neg2 b1)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b85 : ¬ v 85 := u4x3 h.g29.c4895 (neg2 b61) b29 b36
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b47 : v 47 := u9x0 (d10227 v h) (neg2 b61) b57 b36 b29 b48 b41 b7 (neg2 b70)
  have b49 : v 49 := u8x0 (d10229 v h) (neg2 b78) (neg2 b90) (neg2 b61) b29 b48 b41 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b55 : v 55 := u5x2 h.g16.c3145 (neg2 b78) b29 (neg2 b61) b69
  exact u4x4 h.g44.c7821 (neg2 b55) b41 b75 b48

theorem d10231 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 29 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x0 (d10222 v h) b41 b7 (neg2 b1)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b43 : v 43 := u7x0 (d10223 v h) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b34 : v 34 := u4x2 h.g45.c8055 (neg2 b70) b48 b41
  have b36 : ¬ v 36 := u6x0 (d10226 v h) (neg2 b6) b29 b41 b7 (neg2 b1)
  have b5 : v 5 := u6x0 (d10230 v h) b36 b29 b41 b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b55 : ¬ v 55 := u5x0 h.g43.c7815 b41 b75 b82 b48
  have b85 : v 85 := u4x3 h.g45.c8068 b7 (neg2 b77) (neg2 b84)
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  exact u4x4 h.g30.c4922 (neg2 b62) b36 b29 (neg2 b85)

theorem d10232 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x0 (d10222 v h) b41 b7 (neg2 b1)
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : v 43 := u7x0 (d10223 v h) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b6 : ¬ v 6 := u5x0 (d10231 v h) b29 b41 b7 (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b85 : ¬ v 85 := u5x4 h.g28.c4691 (neg2 b54) b29 (neg2 b71) b82
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b91 : ¬ v 91 := u4x0 h.g8.c1065 b7 b56 b63
  have b90 : ¬ v 90 := u4x0 h.g8.c1044 b6 b56 b7
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b62 : ¬ v 62 := u5x0 h.g29.c4900 b36 b76 (neg2 b78) b90
  have b69 : v 69 := u5x4 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b62
  exact u4x4 h.g31.c5110 (neg2 b69) b36 b29 b91

theorem d10233 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x0 (d10222 v h) b41 b7 (neg2 b1)
  have b34 : v 34 := u4x2 h.g45.c8055 (neg2 b70) b48 b41
  have b29 : v 29 := u4x0 (d10232 v h) b41 b7 (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b34)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b55 : ¬ v 55 := u5x0 h.g43.c7815 b41 b75 b82 b48
  exact u4x4 h.g7.c882 (neg2 b84) b7 b55 b6

theorem d10234 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 29 ∨ ¬ v 48 ∨ ¬ v 41 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  exact u4x4 h.g31.c5139 (neg2 b70) b43 b29 b36

theorem d10235 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 57 ∨ v 43 ∨ v 40 ∨ v 6 ∨ v 29 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b90 : v 90 := u5x4 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7580 b6 b78 (neg2 b90)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  exact u5x5 h.g40.c7332 (neg2 b62) b40 b76 (neg2 b82) b47

theorem d10236 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 62 ∨ ¬ v 47 ∨ ¬ v 57 ∨ v 63 ∨ v 78 ∨ ¬ v 84 ∨ v 40 ∨ ¬ v 53 ∨ v 6 ∨ v 29 ∨ ¬ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b76 : v 76 := u5x2 h.g48.c8356 (neg2 b57) b7 (neg2 b84) b90
  have b33 : v 33 := u4x2 h.g40.c7351 (neg2 b62) b40 b90
  have b35 : v 35 := u5x2 h.g48.c8374 (neg2 b57) b7 (neg2 b84) b90
  have b75 : ¬ v 75 := u4x2 h.g40.c7342 (neg2 b62) b40 b90
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b68 : ¬ v 68 := u5x4 h.g17.c3341 (neg2 b85) b29 (neg2 b54) b63
  have b42 : v 42 := u5x1 h.g47.c8304 (neg2 b55) b75 (neg2 b84) b49
  have b28 : v 28 := u5x1 h.g47.c8250 (neg2 b53) b75 (neg2 b84) b49
  have b27 : v 27 := u4x1 h.g13.c2617 (neg2 b76) (neg2 b53) b68
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d10237 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 57 ∨ v 43 ∨ v 40 ∨ v 6 ∨ v 29 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u8x0 (d10235 v h) (neg2 b57) b43 b40 b6 b29 b7 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b34 : v 34 := u4x1 h.g42.c7589 b6 b78 (neg2 b90)
  have b76 : ¬ v 76 := u4x1 h.g42.c7580 b6 b78 (neg2 b90)
  have b71 : v 71 := u4x1 h.g42.c7571 b6 b78 (neg2 b90)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b61 : v 61 := u5x3 h.g24.c4124 (neg2 b71) b43 (neg2 b56) (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b91 : ¬ v 91 := u5x4 h.g48.c8357 (neg2 b57) b7 b76 (neg2 b84)
  have b69 : v 69 := u4x3 h.g17.c3271 (neg2 b82) b33 (neg2 b61)
  exact u5x5 h.g41.c7537 (neg2 b69) b40 b33 (neg2 b82) b91

theorem d10238 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 29 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d10234 v h) b29 (neg2 b48) (neg2 b41) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b47 : v 47 := u8x0 (d10235 v h) (neg2 b57) b43 b40 b6 b29 b7 (neg2 b70)
  have b90 : ¬ v 90 := u9x0 (d10237 v h) (neg2 b57) b43 b40 b6 b29 (neg2 b48) b7 (neg2 b70)
  have b76 : v 76 := u5x2 h.g48.c8356 (neg2 b57) b7 (neg2 b84) b90
  have b35 : v 35 := u5x2 h.g48.c8374 (neg2 b57) b7 (neg2 b84) b90
  have b62 : ¬ v 62 := u13x1 (d10236 v h) b90 (neg2 b47) (neg2 b57) b63 b78 (neg2 b84) b40 (neg2 b53) b6 b29 (neg2 b41) b7
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b28 : v 28 := u4x1 h.g14.c2829 (neg2 b84) (neg2 b53) b62
  have b68 : ¬ v 68 := u5x4 h.g17.c3341 (neg2 b85) b29 (neg2 b54) b63
  have b27 : v 27 := u4x1 h.g13.c2617 (neg2 b76) (neg2 b53) b68
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b34 : ¬ v 34 := u4x1 h.g3.c336 (neg2 b27) (neg2 b28) (neg2 b35)
  have b42 : ¬ v 42 := u4x3 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28)
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b77 : v 77 := u5x2 h.g37.c6898 (neg2 b64) b4 (neg2 b81) b91
  exact u5x5 h.g48.c8368 (neg2 b57) b7 (neg2 b77) b42 b90

theorem d10239 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 85 ∨ v 36 ∨ v 50 ∨ v 6 ∨ v 29 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b77 : v 77 := u8x0 (d9812 v h) (neg2 b62) b85 b36 b29 b50 b7 b6
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b61 : ¬ v 61 := u5x3 h.g16.c3154 (neg2 b78) b29 (neg2 b54) b69
  exact u5x5 h.g25.c4286 (neg2 b77) b49 (neg2 b56) b61 (neg2 b70)

theorem d10240 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 62 ∨ v 85 ∨ v 47 ∨ ¬ v 43 ∨ v 50 ∨ ¬ v 53 ∨ v 29 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b35 : v 35 := u4x1 h.g46.c8077 b7 (neg2 b84) b85
  have b28 : v 28 := u4x1 h.g14.c2829 (neg2 b84) (neg2 b53) b62
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g3.c363 (neg2 b43) (neg2 b28) (neg2 b49)
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  exact u5x5 h.g12.c2482 (neg2 b71) b22 (neg2 b53) b27 b68

theorem d10241 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d10234 v h) b29 (neg2 b48) (neg2 b41) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b36 : ¬ v 36 := u5x0 (d10238 v h) b29 (neg2 b48) b7 (neg2 b1)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b85 : ¬ v 85 := u7x0 (d9810 v h) b36 b29 b47 b7 b6 (neg2 b1)
  have b62 : ¬ v 62 := u10x0 (d10239 v h) b85 b36 b50 b6 b29 (neg2 b48) (neg2 b41) b7 (neg2 b70)
  have b84 : ¬ v 84 := u11x0 (d10240 v h) b62 b85 b47 (neg2 b43) b50 (neg2 b53) b29 (neg2 b48) b7 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b69 : v 69 := u7x3 (d10212 v h) (neg2 b77) b62 b85 b6 b29 b7
  have b35 : v 35 := u5x4 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b83 : v 83 := u5x3 h.g48.c8364 (neg2 b57) b7 (neg2 b77) b49
  exact u4x4 h.g42.c7591 b6 b34 (neg2 b83) b85

theorem d10242 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u4x0 (d10241 v h) (neg2 b48) b7 (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : v 6 := u4x2 h.g4.c522 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b82 : v 82 := u5x3 h.g46.c8173 (neg2 b50) b7 (neg2 b77) b89
  have b84 : ¬ v 84 := u5x3 h.g47.c8176 (neg2 b50) b7 (neg2 b77) b89
  have b26 : v 26 := u4x1 h.g14.c2785 (neg2 b82) (neg2 b60) b69
  have b33 : v 33 := u4x1 h.g17.c3271 (neg2 b82) (neg2 b61) b69
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b39 : v 39 := u5x3 h.g35.c6532 (neg2 b50) b4 (neg2 b74) b89
  have b46 : v 46 := u4x1 h.g38.c7068 (neg2 b70) (neg2 b74) b84
  exact u4x4 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41) (neg2 b48)

theorem d10243 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 63 ∨ v 43 ∨ v 34 ∨ v 40 ∨ v 6 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  exact u4x4 h.g47.c8305 (neg2 b55) b42 b75 b89

theorem d10244 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 63 ∨ v 34 ∨ v 40 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : v 42 := u4x1 h.g21.c3813 (neg2 b77) b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u5x5 h.g18.c3477 (neg2 b90) b34 (neg2 b54) b63 b35

theorem d10245 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 62 ∨ ¬ v 77 ∨ ¬ v 57 ∨ v 34 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : v 42 := u5x3 h.g48.c8368 (neg2 b57) b7 (neg2 b77) b90
  have b83 : v 83 := u5x3 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b90
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u5x5 h.g17.c3297 (neg2 b83) b34 b33 b62 b35

theorem d10246 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 48 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b29 : v 29 := u4x0 (d10241 v h) (neg2 b48) b7 (neg2 b1)
  have b5 : v 5 := u4x0 (d10242 v h) (neg2 b48) b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b41)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b77 : v 77 := u11x0 (d10243 v h) b63 b43 b34 b40 b6 (neg2 b36) b33 (neg2 b29) b7 (neg2 b70)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b62 : ¬ v 62 := u9x0 (d10244 v h) (neg2 b54) (neg2 b77) b63 b34 b40 (neg2 b36) b33 (neg2 b29)
  have b90 : v 90 := u9x0 (d10245 v h) b62 (neg2 b77) (neg2 b57) b34 (neg2 b36) b33 (neg2 b29) b7
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b78 : v 78 := u4x2 h.g42.c7589 b6 b34 (neg2 b90)
  exact u5x5 h.g25.c4313 (neg2 b78) b43 (neg2 b56) b62 (neg2 b70)

theorem d10247 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 33 ∨ ¬ v 5 ∨ ¬ v 48 ∨ ¬ v 41 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u4x4 h.g42.c7569 (neg2 b70) b47 b33 b40

theorem d10248 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 63 ∨ ¬ v 77 ∨ v 6 ∨ v 36 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b85 : v 85 := u4x3 h.g45.c8068 b7 (neg2 b77) (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8070 b7 (neg2 b77) (neg2 b84)
  have b42 : v 42 := u5x4 h.g21.c3828 (neg2 b85) b36 (neg2 b55) b63
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d10249 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 40 ∨ v 84 ∨ v 43 ∨ v 50 ∨ v 6 ∨ v 36 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  exact u5x5 h.g44.c7877 (neg2 b64) b6 (neg2 b76) b84 (neg2 b90)

theorem d10250 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 62 ∨ v 40 ∨ ¬ v 57 ∨ ¬ v 77 ∨ v 43 ∨ v 6 ∨ v 36 ∨ v 33 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : v 42 := u5x3 h.g48.c8368 (neg2 b57) b7 (neg2 b77) b90
  have b83 : v 83 := u5x3 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b90
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b56 : ¬ v 56 := u5x2 h.g25.c4314 (neg2 b78) b43 b62 b49
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b91 : ¬ v 91 := u4x0 h.g8.c1071 b7 b56 b6
  exact u6x6 (d9471 v h) b33 b91 b40 b90 (neg2 b75) (neg2 b55)

theorem d10251 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 50 ∨ v 6 ∨ v 36 ∨ v 33 ∨ ¬ v 48 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b84 : ¬ v 84 := u8x0 (d10248 v h) b63 (neg2 b77) b6 b36 (neg2 b48) (neg2 b41) b7
  have b47 : v 47 := u4x1 h.g42.c7563 (neg2 b70) b33 b84
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u8x0 (d10249 v h) b40 b84 b43 b50 b6 b36 b33
  have b90 : v 90 := u12x0 (d10250 v h) b62 b40 (neg2 b57) (neg2 b77) b43 b6 b36 b33 (neg2 b48) (neg2 b41) b7
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b78 : v 78 := u4x2 h.g42.c7571 b6 b71 (neg2 b90)
  exact u5x5 h.g25.c4313 (neg2 b78) b43 (neg2 b56) b62 (neg2 b70)

theorem d10252 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u4x0 (d10241 v h) (neg2 b48) b7 (neg2 b1)
  have b5 : v 5 := u4x0 (d10242 v h) (neg2 b48) b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b36 : ¬ v 36 := u4x0 (d10246 v h) (neg2 b48) b7 (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b43 : v 43 := u9x0 (d10251 v h) b50 b6 b36 b33 (neg2 b48) (neg2 b41) b7 (neg2 b70)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b63 : ¬ v 63 := u5x3 h.g26.c4487 (neg2 b84) b49 b47 (neg2 b70)
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b68 : v 68 := u5x4 h.g20.c3640 (neg2 b71) b36 (neg2 b55) (neg2 b62)
  exact u4x4 h.g18.c3458 (neg2 b89) b33 b63 (neg2 b68)

theorem d10253 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 5 ∨ v 29 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : v 6 := u4x2 h.g4.c522 b4 b5 b7
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b26 : v 26 := u5x1 h.g39.c7275 (neg2 b60) b76 b83 b47
  have b3 : ¬ v 3 := u4x2 h.g1.c107 (neg2 b1) (neg2 b43) (neg2 b45)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b88 : ¬ v 88 := u5x0 h.g8.c1002 b4 b5 b63 b7
  have b87 : ¬ v 87 := u5x0 h.g7.c957 b3 b56 b63 b7
  have b59 : v 59 := u4x2 h.g4.c489 b3 b5 b7
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b15 : v 15 := u4x0 h.g27.c4543 b29 b36 b87
  have b19 : v 19 := u5x1 h.g39.c7248 (neg2 b59) b76 b83 b47
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b19) (neg2 b26)

theorem d10254 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 85 ∨ ¬ v 84 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 36 ∨ v 57 ∨ v 5 ∨ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u4x1 h.g46.c8077 b7 (neg2 b84) b85
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b75 : v 75 := u5x2 h.g46.c8169 (neg2 b50) b7 (neg2 b84) b49
  have b42 : v 42 := u4x3 h.g19.c3531 b36 (neg2 b55) b57
  have b40 : v 40 := u4x2 h.g38.c7099 b5 (neg2 b75) b85
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10255 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 36 ∨ v 57 ∨ ¬ v 60 ∨ v 5 ∨ v 29 ∨ v 48 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b33 : ¬ v 33 := u10x0 (d10254 v h) b85 (neg2 b84) (neg2 b50) (neg2 b47) b36 b57 b5 b48 b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b55 : ¬ v 55 := u5x2 h.g20.c3640 (neg2 b71) b36 (neg2 b62) b68
  have b54 : v 54 := u5x2 h.g20.c3631 (neg2 b71) b36 (neg2 b62) b68
  have b49 : v 49 := u5x1 h.g26.c4472 (neg2 b84) b55 b48 (neg2 b70)
  have b28 : v 28 := u4x1 h.g14.c2823 (neg2 b84) b55 (neg2 b60)
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  exact u5x5 h.g39.c7292 (neg2 b60) b26 b33 b83 (neg2 b89)

theorem d10256 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 47 ∨ v 36 ∨ v 57 ∨ ¬ v 60 ∨ v 5 ∨ v 29 ∨ v 48 ∨ ¬ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b85 : ¬ v 85 := u4x3 h.g29.c4895 (neg2 b61) b29 b36
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b76 : ¬ v 76 := u5x2 h.g45.c8039 (neg2 b70) b48 b84 (neg2 b90)
  have b34 : v 34 := u4x2 h.g45.c8049 (neg2 b70) b48 b84
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b55 : v 55 := u5x2 h.g16.c3147 (neg2 b78) b29 (neg2 b61) b35
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b49 : v 49 := u5x1 h.g25.c4283 (neg2 b77) b54 b48 (neg2 b70)
  have b28 : v 28 := u4x1 h.g13.c2634 (neg2 b77) b54 (neg2 b60)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  exact u5x5 h.g39.c7280 (neg2 b60) b26 b76 b40 (neg2 b89)

theorem d10257 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 36 ∨ ¬ v 70 ∨ v 57 ∨ ¬ v 60 ∨ v 5 ∨ v 29 ∨ v 48 ∨ ¬ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u11x0 (d10256 v h) (neg2 b47) b36 b57 (neg2 b60) b5 b29 b48 (neg2 b41) b7 (neg2 b70)
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b50 : ¬ v 50 := u11x1 (d10255 v h) b77 (neg2 b47) b36 b57 (neg2 b60) b5 b29 b48 b7 (neg2 b70)
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b42 : v 42 := u4x3 h.g19.c3522 b36 b50 b57
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b55 : ¬ v 55 := u5x2 h.g20.c3640 (neg2 b71) b36 (neg2 b62) b68
  have b40 : v 40 := u5x2 h.g20.c3649 (neg2 b71) b36 (neg2 b62) b68
  have b49 : v 49 := u5x1 h.g26.c4472 (neg2 b84) b55 b48 (neg2 b70)
  exact u4x4 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42) (neg2 b49)

theorem d10258 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 29 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : v 6 := u4x2 h.g4.c522 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u5x0 (d10253 v h) b5 b29 b7 (neg2 b1)
  exact u10x10 (d10257 v h) (neg2 b47) b36 (neg2 b70) b57 (neg2 b60) b5 b29 b48 (neg2 b41) b7

theorem d10259 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 29 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u4x0 (d10258 v h) b29 b7 (neg2 b1)
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b41)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b61 : ¬ v 61 := u9x1 (d10224 v h) b47 (neg2 b36) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b27 : v 27 := u5x1 h.g43.c7761 (neg2 b53) b75 b82 b48
  have b28 : v 28 := u4x1 h.g13.c2640 (neg2 b77) (neg2 b53) b61
  have b42 : v 42 := u4x1 h.g21.c3810 (neg2 b77) b40 b61
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d10260 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : v 5 := u4x0 (d10258 v h) b29 b7 (neg2 b1)
  have b36 : ¬ v 36 := u4x0 (d10259 v h) b29 b7 (neg2 b1)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b3 : ¬ v 3 := u4x2 h.g1.c107 (neg2 b1) (neg2 b43) (neg2 b45)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b88 : ¬ v 88 := u5x0 h.g7.c984 b4 b56 b63 b7
  have b87 : ¬ v 87 := u5x0 h.g7.c957 b3 b56 b63 b7
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b15 : v 15 := u4x0 h.g27.c4543 b29 b36 b87
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b24 : ¬ v 24 := u4x2 h.g3.c359 (neg2 b22) (neg2 b43) (neg2 b45)
  have b19 : ¬ v 19 := u4x3 h.g0.c25 (neg2 b1) (neg2 b15) (neg2 b5)
  have b18 : ¬ v 18 := u4x2 h.g2.c297 (neg2 b15) (neg2 b43) (neg2 b46)
  have b60 : ¬ v 60 := u5x0 h.g39.c7275 b26 b76 b83 b47
  have b59 : ¬ v 59 := u5x0 h.g39.c7248 b19 b76 b83 b47
  have b66 : ¬ v 66 := u4x3 h.g10.c1811 b18 b19 b60
  exact u4x4 h.g12.c2458 b24 b26 b59 b66

theorem d10261 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 62 ∨ v 36 ∨ v 34 ∨ v 57 ∨ ¬ v 29 ∨ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b43 : v 43 := u4x0 h.g23.c4025 b47 b57 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b49 : v 49 := u5x1 h.g26.c4490 (neg2 b84) b47 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  exact u4x4 h.g18.c3474 (neg2 b90) b34 b56 b35

theorem d10262 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 36 ∨ v 34 ∨ v 5 ∨ v 48 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b89 : v 89 := u5x4 h.g47.c8176 (neg2 b50) b7 (neg2 b77) (neg2 b84)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b82 : ¬ v 82 := u4x2 h.g38.c7088 b5 b71 (neg2 b89)
  exact u4x4 h.g43.c7806 (neg2 b54) b34 b82 b48

theorem d10263 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b29 : v 29 := u3x0 (d10260 v h) b7 (neg2 b1)
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : v 6 := u4x2 h.g4.c522 b4 b5 b7
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b47 : v 47 := u8x0 (d10261 v h) (neg2 b62) b36 b34 b57 (neg2 b29) b48 (neg2 b70)
  have b43 : v 43 := u7x0 (d10262 v h) b36 b34 b5 b48 b7 (neg2 b70)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b68 : v 68 := u5x4 h.g20.c3640 (neg2 b71) b36 (neg2 b55) (neg2 b62)
  exact u4x4 h.g18.c3491 (neg2 b90) b34 b33 (neg2 b68)

theorem d10264 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b29 : v 29 := u3x0 (d10260 v h) b7 (neg2 b1)
  have b5 : v 5 := u3x0 (d10263 v h) b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b41)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  exact u4x4 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5) (neg2 b47)

theorem d10265 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : ¬ v 36 := u3x0 (d10264 v h) b7 (neg2 b1)
  have b29 : v 29 := u3x0 (d10260 v h) b7 (neg2 b1)
  have b5 : v 5 := u3x0 (d10263 v h) b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b41 : v 41 := u3x0 (d10233 v h) b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b89 : v 89 := u5x4 h.g47.c8176 (neg2 b50) b7 (neg2 b77) (neg2 b84)
  exact u4x4 h.g40.c7319 (neg2 b61) b33 b83 (neg2 b89)

theorem d10266 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b48 : ¬ v 48 := u3x0 (d10252 v h) b7 (neg2 b1)
  have b29 : v 29 := u3x0 (d10260 v h) b7 (neg2 b1)
  have b5 : v 5 := u3x0 (d10263 v h) b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b36 : ¬ v 36 := u3x0 (d10264 v h) b7 (neg2 b1)
  have b6 : ¬ v 6 := u3x0 (d10265 v h) b7 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b49 : v 49 := u5x1 h.g26.c4490 (neg2 b84) b47 b48 (neg2 b70)
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  exact u4x4 h.g46.c8077 b7 b35 (neg2 b84) b85

theorem d10268 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 34 ∨ ¬ v 84 ∨ v 49 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b55 : ¬ v 55 := u5x2 h.g21.c3777 (neg2 b76) b41 (neg2 b62) b42
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b63 : ¬ v 63 := u4x3 h.g26.c4470 (neg2 b84) b49 b55
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  exact u4x4 h.g8.c1028 (neg2 b89) b5 b63 (neg2 b64)

theorem d10269 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b35 : v 35 := u5x1 (d9761 v h) b49 b42 (neg2 b84) (neg2 b70)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u8x0 (d10268 v h) b34 (neg2 b84) b49 b41 b29 b42 b5
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  exact u4x4 h.g38.c7094 b5 (neg2 b75) b78 (neg2 b89)

theorem d10270 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 43 ∨ v 64 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b50 : v 50 := u4x1 h.g15.c3037 b29 (neg2 b61) b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3046 b29 (neg2 b61) b64
  have b69 : v 69 := u4x3 h.g7.c862 (neg2 b83) b6 (neg2 b50)
  have b90 : ¬ v 90 := u5x4 h.g43.c7682 (neg2 b50) b6 b75 (neg2 b83)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b91 : v 91 := u4x3 h.g45.c8008 (neg2 b69) b41 b77
  have b82 : ¬ v 82 := u5x3 h.g39.c7195 (neg2 b57) b5 b76 b90
  have b56 : v 56 := u5x2 h.g22.c3986 (neg2 b91) b42 b41 (neg2 b69)
  exact u4x4 h.g28.c4755 (neg2 b56) b43 b29 b82

theorem d10271 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 62 ∨ ¬ v 47 ∨ ¬ v 84 ∨ v 64 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b49 : v 49 := u8x3 (d10268 v h) (neg2 b62) b34 (neg2 b84) b41 b29 b42 b5
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  exact u4x4 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35) (neg2 b49)

theorem d10272 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 78 ∨ ¬ v 84 ∨ v 64 ∨ ¬ v 67 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b34 : v 34 := u10x0 (d10271 v h) (neg2 b62) (neg2 b47) (neg2 b84) b64 b6 b41 b29 b42 b5
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b76 : ¬ v 76 := u5x2 h.g43.c7693 (neg2 b50) b6 b41 b89
  have b75 : v 75 := u5x2 h.g43.c7684 (neg2 b50) b6 b41 b89
  have b26 : v 26 := u4x1 h.g13.c2594 (neg2 b75) b61 (neg2 b67)
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b55 : ¬ v 55 := u5x2 h.g22.c3966 (neg2 b90) b41 (neg2 b62) b42
  exact u4x4 h.g14.c2826 (neg2 b84) b28 b55 b27

theorem d10273 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 50 ∨ v 43 ∨ v 64 ∨ ¬ v 67 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : v 47 := u9x0 (d10270 v h) b43 b64 b6 b41 b29 b42 b5 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b40 : v 40 := u4x1 h.g22.c3951 (neg2 b89) b41 b42
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b63 : ¬ v 63 := u5x3 h.g24.c4118 (neg2 b71) b43 b54 (neg2 b70)
  have b26 : v 26 := u4x1 h.g14.c2972 (neg2 b89) b63 (neg2 b67)
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  exact u5x5 h.g12.c2474 (neg2 b71) b22 b54 b27 (neg2 b67)

theorem d10274 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 43 ∨ v 64 ∨ ¬ v 67 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u9x0 (d10270 v h) b43 b64 b6 b41 b29 b42 b5 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b62 : ¬ v 62 := u13x0 (d10272 v h) (neg2 b50) (neg2 b47) b78 (neg2 b84) b64 (neg2 b67) b6 b41 b29 b42 b5 (neg2 b48)
  have b34 : v 34 := u13x0 (d10273 v h) (neg2 b50) b43 b64 (neg2 b67) b6 b41 b29 b42 (neg2 b36) b5 (neg2 b48) (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b76 : ¬ v 76 := u5x2 h.g43.c7693 (neg2 b50) b6 b41 b89
  have b75 : v 75 := u5x2 h.g43.c7684 (neg2 b50) b6 b41 b89
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  exact u5x5 h.g18.c3350 (neg2 b85) b29 b33 b63 (neg2 b68)

theorem d10275 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 64 ∨ ¬ v 67 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b47 : v 47 := u9x0 (d10270 v h) b43 b64 b6 b41 b29 b42 b5 (neg2 b70)
  have b50 : ¬ v 50 := u12x0 (d10274 v h) b43 b64 (neg2 b67) b6 b41 b29 b42 (neg2 b36) b5 (neg2 b48) (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b34 : v 34 := u4x2 h.g15.c3040 b29 b50 b64
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b35 : v 35 := u5x4 h.g18.c3351 (neg2 b85) b29 b33 b63
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  have b75 : ¬ v 75 := u4x0 h.g5.c655 b5 b6 b68
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d10276 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 47 ∨ v 49 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : ¬ v 63 := u5x3 h.g26.c4487 (neg2 b84) b49 b47 (neg2 b70)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b85 : v 85 := u4x3 h.g42.c7585 b6 (neg2 b76) b41
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  exact u5x5 h.g17.c3341 (neg2 b85) b29 (neg2 b54) b63 (neg2 b68)

theorem d10277 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 49 ∨ v 64 ∨ v 6 ∨ v 41 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u9x0 (d10276 v h) b47 b49 b6 b41 b29 b42 b5 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  exact u4x4 h.g15.c3046 b29 (neg2 b54) (neg2 b61) b64

theorem d10278 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u7x0 (d10269 v h) b41 b29 b42 b5 (neg2 b48) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b43 : v 43 := u11x0 (d10275 v h) b64 (neg2 b67) b6 b41 b29 b42 (neg2 b36) b5 (neg2 b48) (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b47 : v 47 := u9x0 (d10277 v h) b49 b64 b6 b41 b29 b42 b5 (neg2 b70)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b91 : ¬ v 91 := u4x0 h.g22.c4005 b42 b40 b41
  have b26 : v 26 := u5x1 h.g41.c7468 (neg2 b67) b77 b40 b91
  have b27 : v 27 := u5x1 h.g44.c7954 (neg2 b67) b77 b41 b91
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d10279 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 64 ∨ ¬ v 67 ∨ v 43 ∨ v 6 ∨ ¬ v 41 ∨ v 29 ∨ v 42 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b50 : v 50 := u4x1 h.g15.c3037 b29 (neg2 b61) b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3046 b29 (neg2 b61) b64
  have b90 : ¬ v 90 := u5x4 h.g43.c7682 (neg2 b50) b6 b75 (neg2 b83)
  have b89 : v 89 := u5x4 h.g43.c7681 (neg2 b50) b6 b75 (neg2 b83)
  have b35 : v 35 := u4x1 h.g48.c8482 (neg2 b61) (neg2 b84) b90
  have b40 : v 40 := u4x1 h.g22.c3945 (neg2 b89) b63 b42
  have b26 : v 26 := u4x1 h.g14.c2972 (neg2 b89) b63 (neg2 b67)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  exact u5x5 h.g12.c2475 (neg2 b71) b22 b54 b27 b28

theorem d10280 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 49 ∨ v 40 ∨ v 78 ∨ ¬ v 84 ∨ v 64 ∨ v 43 ∨ v 6 ∨ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3948 b40 (neg2 b62) b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b63 : ¬ v 63 := u7x0 (d10003 v h) b29 (neg2 b76) b89 b64 b43 b6
  have b56 : ¬ v 56 := u5x0 h.g47.c8329 b49 b75 (neg2 b84) b89
  exact u5x5 h.g17.c3332 (neg2 b85) b29 b56 b63 (neg2 b68)

theorem d10281 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 40 ∨ v 64 ∨ v 43 ∨ v 6 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b62 : ¬ v 62 := u11x0 (d10280 v h) b49 b40 b78 (neg2 b84) b64 b43 b6 b29 b42 b5
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b85 : v 85 := u4x3 h.g38.c7093 b5 (neg2 b75) b78
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  exact u5x5 h.g17.c3335 (neg2 b85) b29 b56 (neg2 b61) (neg2 b68)

theorem d10283 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 75 ∨ ¬ v 49 ∨ v 40 ∨ ¬ v 47 ∨ v 64 ∨ v 43 ∨ v 6 ∨ v 29 ∨ v 42 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b56 : v 56 := u5x2 h.g17.c3339 (neg2 b85) b29 b34 b35
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b63 : ¬ v 63 := u4x2 h.g23.c4019 b43 (neg2 b56) (neg2 b70)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  exact u4x4 h.g22.c3945 (neg2 b89) b40 b63 b42

theorem d10284 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 62 ∨ ¬ v 49 ∨ ¬ v 47 ∨ ¬ v 84 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  exact u4x4 h.g17.c3324 (neg2 b84) b35 b33 b62

theorem d10285 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 40 ∨ ¬ v 47 ∨ v 64 ∨ v 43 ∨ v 6 ∨ v 29 ∨ v 42 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u9x0 (d10281 v h) b40 b64 b43 b6 b29 b42 b5 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b75 : v 75 := u11x1 (d10283 v h) b34 (neg2 b49) b40 (neg2 b47) b64 b43 b6 b29 b42 (neg2 b70)
  have b57 : ¬ v 57 := u5x0 h.g39.c7207 b5 (neg2 b75) b40 b90
  have b61 : v 61 := u5x3 h.g20.c3738 (neg2 b75) b40 b54 b42
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  exact u5x5 h.g17.c3335 (neg2 b85) b29 b56 (neg2 b61) (neg2 b68)

theorem d10286 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b41 : v 41 := u6x0 (d10278 v h) b29 (neg2 b36) b5 (neg2 b48) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b47 : v 47 := u11x0 (d10279 v h) b64 (neg2 b67) b43 b6 (neg2 b41) b29 b42 (neg2 b36) b5 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b49 : v 49 := u9x0 (d10281 v h) b40 b64 b43 b6 b29 b42 b5 (neg2 b70)
  have b34 : v 34 := u10x0 (d10285 v h) b40 (neg2 b47) b64 b43 b6 b29 b42 b5 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b62 : v 62 := u6x1 (d10284 v h) (neg2 b34) (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b71 : ¬ v 71 := u5x0 h.g24.c4115 b43 b54 b61 (neg2 b70)
  exact u4x4 h.g42.c7571 b6 b71 b78 (neg2 b90)

theorem d10287 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 35 ∨ v 42 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  exact u5x5 (d9772 v h) b42 b35 b49 b43 (neg2 b70)

theorem d10291 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 84 ∨ v 43 ∨ v 41 ∨ v 6 ∨ v 35 ∨ v 42 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b55 : ¬ v 55 := u5x2 h.g22.c3966 (neg2 b90) b41 (neg2 b62) b42
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  exact u5x5 h.g24.c4124 (neg2 b71) b43 (neg2 b56) b61 (neg2 b70)

theorem d10292 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 43 ∨ v 41 ∨ v 6 ∨ v 35 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u8x0 (d10291 v h) (neg2 b84) b43 b41 b6 b35 b42 (neg2 b70)
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b54 : ¬ v 54 := u4x2 h.g17.c3315 (neg2 b84) b35 b62
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b75 : ¬ v 75 := u5x0 h.g21.c3744 b40 b54 b41 b42
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  exact u4x4 h.g22.c3951 (neg2 b89) b40 b41 b42

theorem d10293 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 41 ∨ v 6 ∨ v 35 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : ¬ v 84 := u9x0 (d10292 v h) b43 b41 b6 b35 (neg2 b29) b42 (neg2 b36) (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b40 : v 40 := u4x2 h.g21.c3816 (neg2 b77) b42 b41
  have b55 : ¬ v 55 := u4x2 h.g21.c3807 (neg2 b77) b42 b41
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b62 : ¬ v 62 := u4x0 h.g48.c8503 b42 (neg2 b77) b90
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  exact u4x4 h.g38.c7103 b5 b33 b78 (neg2 b89)

theorem d10294 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b29 : v 29 := u5x0 (d10286 v h) (neg2 b36) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b6 : ¬ v 6 := u5x0 (d10287 v h) b35 b42 (neg2 b48) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : v 43 := u9x0 (d10293 v h) b41 b6 b35 (neg2 b29) b42 (neg2 b36) b5 (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b84 : ¬ v 84 := u5x3 (d9761 v h) b49 b35 b42 (neg2 b70)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u5x5 h.g30.c5033 (neg2 b67) b22 b77 b84 (neg2 b85)

theorem d10295 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 34 ∨ v 43 ∨ v 35 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b89 : v 89 := u5x4 h.g47.c8320 (neg2 b55) b42 b35 (neg2 b84)
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  exact u5x5 h.g24.c4118 (neg2 b71) b43 b54 (neg2 b63) (neg2 b70)

theorem d10296 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b29 : v 29 := u5x0 (d10286 v h) (neg2 b36) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b6 : ¬ v 6 := u5x0 (d10287 v h) b35 b42 (neg2 b48) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b41 : v 41 := u5x0 (d10294 v h) (neg2 b36) b5 (neg2 b48) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b49 : v 49 := u5x2 (d9772 v h) b42 b35 b43 (neg2 b70)
  have b84 : ¬ v 84 := u9x0 (d10295 v h) b34 b43 b35 (neg2 b29) b42 (neg2 b36) b5 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b27 : v 27 := u5x1 h.g45.c7966 (neg2 b67) b34 b84 b91
  have b74 : ¬ v 74 := u5x0 h.g5.c628 b4 b5 b6 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b81 : v 81 := u4x2 h.g27.c4548 b22 b74 b43
  have b88 : v 88 := u4x3 h.g46.c8143 b28 b74 b42
  exact u4x4 h.g34.c6440 b4 b71 (neg2 b81) (neg2 b88)

theorem d10297 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 55 ∨ ¬ v 50 ∨ v 41 ∨ ¬ v 67 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b75 : v 75 := u5x2 h.g43.c7685 (neg2 b50) b6 b41 (neg2 b90)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b61 : ¬ v 61 := u5x3 h.g16.c3146 (neg2 b78) b29 b55 (neg2 b68)
  have b47 : v 47 := u4x1 h.g24.c4241 (neg2 b75) b61 (neg2 b70)
  have b26 : v 26 := u4x1 h.g13.c2594 (neg2 b75) b61 (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  exact u5x5 h.g13.c2663 (neg2 b78) b22 b55 b27 (neg2 b67)

theorem d10298 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 84 ∨ ¬ v 50 ∨ v 41 ∨ v 49 ∨ v 6 ∨ v 29 ∨ v 36 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b90 : ¬ v 90 := u5x4 h.g43.c7685 (neg2 b50) b6 b75 b41
  exact u4x4 h.g29.c4894 (neg2 b61) b29 b36 b90

theorem d10299 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 33 ∨ ¬ v 47 ∨ v 84 ∨ v 62 ∨ v 55 ∨ ¬ v 67 ∨ ¬ v 43 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u4x2 h.g38.c7103 b5 b33 (neg2 b89)
  have b26 : v 26 := u5x1 h.g41.c7481 (neg2 b67) b33 b84 (neg2 b89)
  have b22 : v 22 := u5x1 h.g13.c2657 (neg2 b78) b55 b62 (neg2 b67)
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26) (neg2 b47)

theorem d10300 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 47 ∨ v 84 ∨ v 62 ∨ v 55 ∨ ¬ v 50 ∨ v 41 ∨ ¬ v 67 ∨ v 6 ∨ ¬ v 43 ∨ v 29 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u9x0 (d10299 v h) b33 (neg2 b47) b84 b62 b55 (neg2 b67) (neg2 b43) b5
  have b75 : v 75 := u5x2 h.g43.c7684 (neg2 b50) b6 b41 b89
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b85 : ¬ v 85 := u4x3 h.g31.c5084 (neg2 b68) b29 b36
  have b78 : ¬ v 78 := u5x0 h.g16.c3143 b29 b55 b62 (neg2 b68)
  exact u4x4 h.g38.c7102 b5 b33 b78 b85

theorem d10301 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b6 : ¬ v 6 := u4x2 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b48)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b62 : ¬ v 62 := u11x0 (d10297 v h) b55 (neg2 b50) b41 (neg2 b67) b6 b29 b36 b5 (neg2 b48) (neg2 b70)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b47 : v 47 := u9x0 (d10298 v h) b84 (neg2 b50) b41 b49 b6 b29 b36 (neg2 b70)
  have b33 : v 33 := u13x0 (d10300 v h) (neg2 b47) b84 b62 b55 (neg2 b50) b41 (neg2 b67) b6 (neg2 b43) b29 b36 b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  have b22 : v 22 := u4x0 h.g27.c4571 b29 b36 (neg2 b85)
  have b81 : ¬ v 81 := u5x2 (d8935 v h) b29 b84 b36 (neg2 b85)
  have b88 : ¬ v 88 := u5x3 (d9401 v h) b29 b62 b36 (neg2 b85)
  have b74 : ¬ v 74 := u5x0 h.g5.c628 b4 b5 b6 b68
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  exact u4x4 h.g39.c7165 b26 b74 b81 b88

theorem d10302 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 41 ∨ v 64 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  exact u4x4 h.g15.c3058 b29 b33 b34 b64

theorem d10303 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 42 ∨ ¬ v 84 ∨ ¬ v 41 ∨ v 64 ∨ ¬ v 67 ∨ v 49 ∨ v 29 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b35 : ¬ v 35 := u6x0 (d10302 v h) (neg2 b40) (neg2 b42) (neg2 b41) b64 b29
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d10304 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 84 ∨ ¬ v 41 ∨ v 64 ∨ ¬ v 67 ∨ v 49 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b47 : v 47 := u5x2 h.g26.c4484 (neg2 b84) b49 b62 (neg2 b70)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g28.c4733 (neg2 b55) b36 b29
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b33 : v 33 := u4x1 h.g38.c7109 b5 b40 (neg2 b89)
  have b76 : v 76 := u5x2 h.g39.c7199 (neg2 b57) b5 b40 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b78 : v 78 := u4x2 h.g42.c7579 b6 (neg2 b76) b85
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b90 : ¬ v 90 := u4x0 h.g18.c3473 b34 b56 (neg2 b68)
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b27 : v 27 := u4x1 h.g13.c2609 (neg2 b76) b54 (neg2 b67)
  have b22 : v 22 := u5x1 h.g12.c2468 (neg2 b71) b54 b61 (neg2 b67)
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d10305 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 41 ∨ ¬ v 70 ∨ v 64 ∨ ¬ v 67 ∨ v 49 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b62 : v 62 := u12x0 (d10304 v h) (neg2 b84) (neg2 b41) b64 (neg2 b67) b49 b6 b29 b36 b5 (neg2 b48) (neg2 b70)
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b42 : ¬ v 42 := u9x1 (d10303 v h) (neg2 b62) (neg2 b84) (neg2 b41) b64 (neg2 b67) b49 b29 b36
  exact u8x8 (d9758 v h) b55 (neg2 b84) b49 b42 b6 b36 b29 (neg2 b70)

theorem d10306 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 42 ∨ v 84 ∨ ¬ v 41 ∨ v 64 ∨ v 49 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b35 : ¬ v 35 := u6x0 (d10302 v h) (neg2 b40) (neg2 b42) (neg2 b41) b64 b29
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b61 : ¬ v 61 := u9x0 (d9745 v h) b85 b55 b49 b35 b6 b36 b29 b5
  exact u4x4 h.g25.c4296 (neg2 b77) b49 b47 b61

theorem d10307 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 84 ∨ v 64 ∨ v 49 ∨ v 6 ∨ v 29 ∨ v 36 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b50 : v 50 := u4x1 h.g15.c3037 b29 (neg2 b61) b64
  exact u5x5 h.g43.c7679 (neg2 b50) b6 b75 b82 (neg2 b90)

theorem d10308 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 54 ∨ v 34 ∨ ¬ v 57 ∨ v 40 ∨ v 84 ∨ ¬ v 67 ∨ v 6 ∨ ¬ v 43 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : v 76 := u5x2 h.g39.c7199 (neg2 b57) b5 b40 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b27 : v 27 := u4x1 h.g13.c2609 (neg2 b76) b54 (neg2 b67)
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  exact u5x5 h.g12.c2468 (neg2 b71) b22 b54 b61 (neg2 b67)

theorem d10309 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 40 ∨ ¬ v 47 ∨ v 62 ∨ v 84 ∨ v 64 ∨ ¬ v 67 ∨ v 6 ∨ ¬ v 43 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b89 : ¬ v 89 := u13x0 (d10308 v h) b54 b34 (neg2 b57) b40 b84 (neg2 b67) b6 (neg2 b43) b29 b36 b5 (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b82 : v 82 := u5x3 h.g43.c7696 (neg2 b50) b6 b34 b89
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b26 : v 26 := u4x1 h.g14.c2783 (neg2 b82) b62 (neg2 b67)
  have b85 : ¬ v 85 := u4x3 h.g31.c5111 (neg2 b69) b36 b29
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  exact u5x5 h.g13.c2663 (neg2 b78) b22 b55 b27 (neg2 b67)

theorem d10310 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 41 ∨ v 64 ∨ ¬ v 67 ∨ v 49 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : ¬ v 84 := u11x0 (d10305 v h) (neg2 b41) (neg2 b70) b64 (neg2 b67) b49 b6 b29 b36 b5 (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b62 : ¬ v 62 := u12x0 (d10306 v h) (neg2 b42) b84 (neg2 b41) b64 b49 b6 b29 b36 b5 (neg2 b48) (neg2 b70)
  have b47 : v 47 := u9x0 (d10307 v h) b62 b84 b64 b49 b6 b29 b36 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b34 : v 34 := u13x0 (d10309 v h) b40 (neg2 b47) b62 b84 b64 (neg2 b67) b6 (neg2 b43) b29 b36 b5 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b78 : ¬ v 78 := u5x0 h.g16.c3162 b29 b33 b62 b35
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b90 : v 90 := u5x4 h.g39.c7216 (neg2 b57) b5 b33 b40
  have b71 : v 71 := u4x1 h.g42.c7571 b6 b78 (neg2 b90)
  have b68 : ¬ v 68 := u4x0 h.g31.c5084 b29 b36 (neg2 b85)
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d10311 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 42 ∨ v 84 ∨ ¬ v 41 ∨ v 64 ∨ v 49 ∨ v 36 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g41.c7545 (neg2 b70) b47 b77 b84

theorem d10312 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b6 : ¬ v 6 := u4x2 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b41 : v 41 := u5x0 (d10301 v h) b29 b5 (neg2 b48) (neg2 b1)
  have b84 : ¬ v 84 := u11x0 (d10305 v h) (neg2 b41) (neg2 b70) b64 (neg2 b67) b49 b6 b29 b36 b5 (neg2 b48)
  have b42 : ¬ v 42 := u11x0 (d10310 v h) (neg2 b41) b64 (neg2 b67) b49 b6 b29 b36 b5 (neg2 b48) (neg2 b70)
  have b62 : ¬ v 62 := u9x0 (d10311 v h) b42 b84 (neg2 b41) b64 b49 b36 (neg2 b48) (neg2 b70)
  have b47 : v 47 := u9x0 (d10307 v h) b62 b84 b64 b49 b6 b29 b36 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b34 : v 34 := u13x0 (d10309 v h) b40 (neg2 b47) b62 b84 b64 (neg2 b67) b6 (neg2 b43) b29 b36 b5 (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g38.c7109 b5 b33 b40
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  exact u10x10 (d9870 v h) (neg2 b85) b54 (neg2 b67) b42 b29 b84 b49 (neg2 b7) b6 (neg2 b1)

theorem d10313 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 49 ∨ ¬ v 77 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : ¬ v 61 := u4x0 h.g48.c8484 b35 (neg2 b84) b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  exact u5x5 h.g25.c4277 (neg2 b77) b49 b54 b61 (neg2 b70)

theorem d10314 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 49 ∨ v 34 ∨ v 43 ∨ v 35 ∨ v 36 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  exact u5x5 h.g17.c3282 (neg2 b83) b34 b55 (neg2 b61) b35

theorem d10315 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 49 ∨ v 34 ∨ v 41 ∨ v 71 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  exact u4x4 h.g38.c7088 b5 b71 (neg2 b82) (neg2 b89)

theorem d10316 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 83 ∨ v 63 ∨ v 54 ∨ v 34 ∨ v 41 ∨ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u4x3 h.g21.c3770 (neg2 b76) b41 b54
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b89 : v 89 := u5x4 h.g44.c7825 (neg2 b55) b41 (neg2 b76) (neg2 b83)
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  exact u4x4 h.g8.c1028 (neg2 b89) b5 b63 (neg2 b64)

theorem d10317 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 41 ∨ v 43 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b29 : v 29 := u4x0 (d10312 v h) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b54 : ¬ v 54 := u7x0 (d10315 v h) b49 b34 b41 b71 b35 b5
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  exact u5x5 h.g40.c7391 (neg2 b64) b5 (neg2 b75) b84 (neg2 b89)

theorem d10318 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 40 ∨ v 55 ∨ v 90 ∨ ¬ v 85 ∨ v 6 ∨ v 43 ∨ ¬ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b49 : v 49 := u5x1 (d10313 v h) (neg2 b84) (neg2 b77) b35 (neg2 b70)
  have b42 : v 42 := u9x4 (d9762 v h) b55 (neg2 b77) b43 b35 b6 b36 (neg2 b84) b5
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b89 : v 89 := u8x2 (d10002 v h) b36 b90 b5 (neg2 b62) b43 b6 (neg2 b1)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  have b26 : v 26 := u4x1 h.g14.c2972 (neg2 b89) b63 (neg2 b67)
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u5x5 h.g14.c2846 (neg2 b85) b22 b56 b63 (neg2 b67)

theorem d10319 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 49 ∨ v 84 ∨ v 55 ∨ v 90 ∨ ¬ v 85 ∨ v 6 ∨ v 43 ∨ ¬ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b89 : v 89 := u8x2 (d10002 v h) b36 b90 b5 (neg2 b62) b43 b6 (neg2 b1)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b33 : v 33 := u4x1 h.g41.c7508 (neg2 b68) b84 (neg2 b89)
  have b82 : ¬ v 82 := u4x2 h.g38.c7088 b5 b71 (neg2 b89)
  have b78 : v 78 := u4x2 h.g38.c7085 b5 b71 (neg2 b89)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b63 : ¬ v 63 := u5x3 h.g25.c4307 (neg2 b78) b43 b55 (neg2 b70)
  have b22 : v 22 := u5x1 h.g14.c2846 (neg2 b85) b56 b63 (neg2 b67)
  have b26 : v 26 := u4x1 h.g14.c2972 (neg2 b89) b63 (neg2 b67)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d10320 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 41 ∨ v 43 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b29 : v 29 := u4x0 (d10312 v h) b5 (neg2 b48) (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d10317 v h) b41 b43 b5 (neg2 b48) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b84 : ¬ v 84 := u11x0 (d10318 v h) (neg2 b40) b55 b90 (neg2 b85) b6 b43 (neg2 b29) b36 b5 (neg2 b1)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b62 : ¬ v 62 := u12x0 (d10319 v h) b49 b84 b55 b90 (neg2 b85) b6 b43 (neg2 b29) b36 b5 (neg2 b1)
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b34 : v 34 := u5x2 h.g43.c7702 (neg2 b50) b6 b41 b89
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  exact u10x10 (d9769 v h) b55 b35 b49 b36 b39 b32 b6 b43 (neg2 b70) b5

theorem d10321 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 49 ∨ v 84 ∨ ¬ v 40 ∨ v 90 ∨ ¬ v 85 ∨ v 6 ∨ v 43 ∨ ¬ v 29 ∨ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b42 : v 42 := u4x1 h.g49.c8512 (neg2 b62) b35 b90
  have b89 : v 89 := u8x2 (d10002 v h) b36 b90 b5 (neg2 b62) b43 b6 (neg2 b1)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b33 : v 33 := u4x1 h.g41.c7508 (neg2 b68) b84 (neg2 b89)
  have b82 : ¬ v 82 := u4x2 h.g38.c7088 b5 b71 (neg2 b89)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b56 : ¬ v 56 := u5x0 h.g28.c4736 b43 b75 b82 (neg2 b85)
  have b26 : v 26 := u4x1 h.g14.c2972 (neg2 b89) b63 (neg2 b67)
  have b22 : v 22 := u5x1 h.g14.c2846 (neg2 b85) b56 b63 (neg2 b67)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d10322 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 43 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b29 : v 29 := u4x0 (d10312 v h) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d10317 v h) b41 b43 b5 (neg2 b48) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b84 : ¬ v 84 := u11x0 (d10318 v h) (neg2 b40) b55 b90 (neg2 b85) b6 b43 (neg2 b29) b36 b5 (neg2 b1)
  have b49 : v 49 := u6x0 (d10320 v h) b41 b43 b5 (neg2 b48) (neg2 b1)
  have b62 : ¬ v 62 := u12x0 (d10321 v h) (neg2 b49) b84 (neg2 b40) b90 (neg2 b85) b6 b43 (neg2 b29) b36 b5 (neg2 b1)
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  exact u4x4 h.g21.c3798 (neg2 b77) b42 b54 b41

theorem d10323 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 41 ∨ v 35 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : v 42 := u5x2 (d10287 v h) (neg2 b6) b35 (neg2 b48) (neg2 b1)
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d10324 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 6 ∨ ¬ v 41 ∨ v 43 ∨ v 35 ∨ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b49 : v 49 := u5x1 (d10313 v h) (neg2 b84) (neg2 b77) b35 (neg2 b70)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b55 : v 55 := u9x0 (d9762 v h) (neg2 b77) b43 b35 b42 b6 b36 (neg2 b84) b5
  have b90 : v 90 := u5x2 (d9045 v h) b42 b35 (neg2 b77) (neg2 b55)
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b89 : v 89 := u5x4 h.g47.c8320 (neg2 b55) b42 b35 (neg2 b84)
  have b83 : ¬ v 83 := u4x2 h.g42.c7574 b6 b71 (neg2 b90)
  exact u5x5 h.g39.c7202 (neg2 b57) b5 (neg2 b75) b83 (neg2 b89)

theorem d10325 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 49 ∨ v 64 ∨ v 6 ∨ ¬ v 41 ∨ v 43 ∨ v 35 ∨ v 36 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : ¬ v 84 := u9x0 (d10324 v h) b6 (neg2 b41) b43 b35 b36 b5 (neg2 b48) (neg2 b70)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  have b34 : v 34 := u7x2 (d10314 v h) b47 b49 b43 b35 b36 (neg2 b70)
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d10326 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 71 ∨ v 43 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u5x0 h.g25.c4322 b43 b47 b62 (neg2 b70)
  exact u4x4 h.g38.c7086 b5 b71 b78 b47

theorem d10327 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 57 ∨ v 40 ∨ v 62 ∨ v 49 ∨ v 84 ∨ v 6 ∨ v 71 ∨ v 43 ∨ v 35 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : v 47 := u6x0 (d10326 v h) b62 b71 b43 b5 (neg2 b70)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b90 : v 90 := u5x4 h.g39.c7207 (neg2 b57) b5 (neg2 b75) b40
  have b78 : v 78 := u4x2 h.g42.c7571 b6 b71 (neg2 b90)
  have b83 : ¬ v 83 := u4x2 h.g42.c7574 b6 b71 (neg2 b90)
  have b34 : v 34 := u4x1 h.g45.c7994 (neg2 b68) b84 (neg2 b90)
  have b56 : ¬ v 56 := u5x2 h.g25.c4313 (neg2 b78) b43 b62 (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  exact u5x5 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b84 b91

theorem d10328 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 43 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b29 : v 29 := u4x0 (d10312 v h) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b41 : v 41 := u5x0 (d10322 v h) b43 b5 (neg2 b48) (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d10323 v h) (neg2 b41) b35 (neg2 b48) (neg2 b1)
  have b84 : ¬ v 84 := u9x0 (d10324 v h) b6 (neg2 b41) b43 b35 b36 b5 (neg2 b48) (neg2 b70)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b62 : ¬ v 62 := u11x0 (d10325 v h) b49 b64 b6 (neg2 b41) b43 b35 b36 b5 (neg2 b48) (neg2 b70)
  have b47 : v 47 := u6x0 (d10326 v h) b62 b71 b43 b5 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b75 : ¬ v 75 := u13x0 (d10327 v h) (neg2 b57) b40 b62 b49 b84 b6 b71 b43 b35 b5 (neg2 b48) (neg2 b70)
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b33 : v 33 := u5x2 h.g39.c7216 (neg2 b57) b5 b40 b90
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  exact u9x9 (d9768 v h) b78 b49 b71 (neg2 b77) b39 b32 b6 (neg2 b70) b5

theorem d10329 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 42 ∨ v 6 ∨ ¬ v 41 ∨ v 71 ∨ v 43 ∨ v 35 ∨ v 36 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b82 : v 82 := u5x3 h.g43.c7688 (neg2 b50) b6 (neg2 b76) (neg2 b90)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g38.c7089 b5 b71 (neg2 b82) b47

theorem d10330 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b29 : v 29 := u4x0 (d10312 v h) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b41 : v 41 := u5x0 (d10322 v h) b43 b5 (neg2 b48) (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d10323 v h) (neg2 b41) b35 (neg2 b48) (neg2 b1)
  have b49 : v 49 := u5x0 (d10328 v h) b43 b5 (neg2 b48) (neg2 b1)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b62 : ¬ v 62 := u10x0 (d10329 v h) b42 b6 (neg2 b41) b71 b43 b35 b36 b5 (neg2 b48)
  have b47 : v 47 := u6x0 (d10326 v h) b62 b71 b43 b5 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  exact u4x4 h.g42.c7571 b6 b71 b78 (neg2 b90)

theorem d10331 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 64 ∨ v 34 ∨ v 49 ∨ v 6 ∨ ¬ v 43 ∨ v 35 ∨ ¬ v 29 ∨ v 36 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  exact u4x4 h.g25.c4296 (neg2 b77) b49 b47 b61

theorem d10332 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 67 ∨ v 34 ∨ v 49 ∨ v 35 ∨ v 36 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u5x5 h.g30.c5038 (neg2 b67) b22 b77 b36 b91

theorem d10333 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 84 ∨ v 34 ∨ v 49 ∨ v 6 ∨ v 35 ∨ v 36 ∨ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b85 : v 85 := u4x3 h.g42.c7591 b6 b34 (neg2 b83)
  exact u5x5 h.g21.c3827 (neg2 b85) b36 (neg2 b55) b63 (neg2 b69)

theorem d10334 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b36 : ¬ v 36 := u4x0 (d10296 v h) b5 (neg2 b48) (neg2 b1)
  have b29 : v 29 := u4x0 (d10312 v h) b5 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b43 : v 43 := u4x0 (d10330 v h) b5 (neg2 b48) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b41 : v 41 := u10x0 (d10331 v h) b64 b34 b49 b6 (neg2 b43) b35 (neg2 b29) b36 (neg2 b70)
  have b84 : ¬ v 84 := u7x0 (d10332 v h) (neg2 b67) b34 b49 b35 b36 (neg2 b1)
  have b47 : v 47 := u9x0 (d10333 v h) b84 b34 b49 b6 b35 b36 b5 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  exact u5x5 h.g39.c7216 (neg2 b57) b5 b33 b40 b90

theorem d10335 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 63 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  exact u5x5 h.g41.c7549 (neg2 b70) b47 b77 b40 b91

theorem d10336 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 43 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u3x0 (d10334 v h) (neg2 b48) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b36 : ¬ v 36 := u6x0 (d10335 v h) b63 b47 (neg2 b6) (neg2 b5) (neg2 b1)
  have b29 : v 29 := u4x2 h.g31.c5139 (neg2 b70) b43 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  exact u7x7 (d10314 v h) b47 b49 b34 b43 b35 b36 (neg2 b70)

theorem d10337 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 84 ∨ v 40 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b89 : ¬ v 89 := u4x0 h.g22.c3951 b40 b41 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d10338 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 33 ∨ v 49 ∨ v 78 ∨ v 40 ∨ v 42 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  exact u4x4 h.g42.c7580 b6 (neg2 b76) b78 (neg2 b90)

theorem d10339 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 29 ∨ ¬ v 36 ∨ v 6 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u7x0 (d10338 v h) b33 b49 b78 b40 b42 b6
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b64 : v 64 := u4x3 h.g15.c3055 b29 b33 (neg2 b61)
  have b90 : v 90 := u5x4 h.g40.c7315 (neg2 b61) b33 (neg2 b75) b40
  exact u5x5 h.g44.c7871 (neg2 b64) b6 b77 (neg2 b83) (neg2 b90)

theorem d10340 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 36 ∨ v 6 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b49 : v 49 := u7x0 (d10339 v h) b29 (neg2 b36) b6 b43 (neg2 b5) (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  exact u4x4 h.g17.c3309 (neg2 b84) b35 b55 (neg2 b61)

theorem d10341 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 6 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b29 : v 29 := u6x0 (d10340 v h) (neg2 b36) b6 b43 (neg2 b5) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b49 : v 49 := u5x2 (d9772 v h) b42 b35 b43 (neg2 b70)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d10343 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 40 ∨ v 84 ∨ v 33 ∨ v 36 ∨ v 6 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  exact u5x5 h.g44.c7877 (neg2 b64) b6 (neg2 b76) b84 (neg2 b90)

theorem d10344 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 6 ∨ v 43 ∨ ¬ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b36 : ¬ v 36 := u5x0 (d10341 v h) b6 b43 (neg2 b5) (neg2 b1)
  have b29 : v 29 := u4x2 h.g31.c5139 (neg2 b70) b43 b36
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b62 : ¬ v 62 := u7x0 (d10343 v h) b40 b84 b33 b36 b6 b43
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  exact u4x4 h.g42.c7574 b6 b71 (neg2 b83) (neg2 b90)

theorem d10345 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u3x0 (d10334 v h) (neg2 b48) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10336 v h) b43 (neg2 b48) (neg2 b1)
  have b36 : ¬ v 36 := u5x0 (d10341 v h) b6 b43 (neg2 b5) (neg2 b1)
  have b29 : v 29 := u4x2 h.g31.c5139 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b49 : v 49 := u5x0 (d10344 v h) b6 b43 (neg2 b5) (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b54 : ¬ v 54 := u5x0 h.g47.c8281 b35 (neg2 b77) b82 b89
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  exact u4x4 h.g21.c3795 (neg2 b77) b42 b54 (neg2 b62)

theorem d10346 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u3x0 (d10334 v h) (neg2 b48) (neg2 b1)
  have b43 : v 43 := u3x0 (d10345 v h) (neg2 b48) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  exact u4x4 h.g21.c3816 (neg2 b77) b42 b40 b41

theorem d10347 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 29 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : ¬ v 36 := u3x0 (d10346 v h) (neg2 b48) (neg2 b1)
  have b5 : v 5 := u3x0 (d10334 v h) (neg2 b48) (neg2 b1)
  have b43 : v 43 := u3x0 (d10345 v h) (neg2 b48) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b48)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b55 : v 55 := u8x0 (d9758 v h) (neg2 b84) b49 b42 b6 b36 b29 (neg2 b70)
  exact u4x4 h.g19.c3534 b36 (neg2 b55) (neg2 b62) b42

theorem d10348 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 35 ∨ v 29 ∨ v 36 ∨ v 47 ∨ v 49 ∨ v 6 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  exact u5x5 h.g43.c7682 (neg2 b50) b6 b75 (neg2 b83) (neg2 b90)

theorem d10349 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : ¬ v 36 := u3x0 (d10346 v h) (neg2 b48) (neg2 b1)
  have b5 : v 5 := u3x0 (d10334 v h) (neg2 b48) (neg2 b1)
  have b43 : v 43 := u3x0 (d10345 v h) (neg2 b48) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b48)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b33 : v 33 := u4x0 (d10347 v h) b29 (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b40 : v 40 := u8x0 (d10348 v h) b35 b29 b36 b47 b49 b6 (neg2 b70)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b84 : ¬ v 84 := u5x3 (d9761 v h) b49 b35 b42 (neg2 b70)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  exact u4x4 h.g25.c4296 (neg2 b77) b49 b47 b61

theorem d10350 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b5 : v 5 := u3x0 (d10334 v h) (neg2 b48) (neg2 b1)
  have b43 : v 43 := u3x0 (d10345 v h) (neg2 b48) (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b29 : v 29 := u3x0 (d10349 v h) (neg2 b48) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  exact u4x4 h.g17.c3330 (neg2 b84) b35 b33 b34

theorem d10351 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 43 ∨ ¬ v 36 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g22.c3960 b41 b56 b42
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b34 : v 34 := u4x2 h.g45.c8055 (neg2 b70) b48 b41
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b62 : ¬ v 62 := u7x5 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b6)
  have b55 : ¬ v 55 := u4x2 h.g21.c3807 (neg2 b77) b42 b41
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b84 : v 84 := u5x3 h.g31.c5131 (neg2 b70) b43 b29 b91
  exact u4x4 h.g17.c3306 (neg2 b84) b35 b55 b62

theorem d10352 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10351 v h) b43 (neg2 b36) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b54 : v 54 := u5x2 h.g24.c4121 (neg2 b71) b43 b48 (neg2 b70)
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b89 : ¬ v 89 := u5x4 h.g39.c7196 (neg2 b57) b5 b76 (neg2 b82)
  have b90 : v 90 := u5x4 h.g39.c7195 (neg2 b57) b5 b76 (neg2 b82)
  have b41 : v 41 := u4x1 h.g22.c3959 (neg2 b90) b56 (neg2 b69)
  have b35 : v 35 := u4x1 h.g47.c8296 (neg2 b54) b42 b89
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b35)
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b74 : ¬ v 74 := u5x2 h.g35.c6529 (neg2 b50) b4 (neg2 b81) b89
  have b88 : ¬ v 88 := u5x4 h.g36.c6710 (neg2 b57) b4 b76 (neg2 b81)
  exact u4x4 h.g46.c8140 b28 b74 (neg2 b84) b88

theorem d10353 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10351 v h) b43 (neg2 b36) (neg2 b1)
  have b29 : v 29 := u5x0 (d10352 v h) b43 (neg2 b36) b5 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b41 : v 41 := u9x1 (d10293 v h) b43 b6 b35 (neg2 b29) b42 (neg2 b36) b5 (neg2 b70)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  exact u9x9 (d10295 v h) (neg2 b84) b34 b43 b35 (neg2 b29) b42 (neg2 b36) b5 (neg2 b70)

theorem d10354 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 43 ∨ ¬ v 36 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b40 : v 40 := u4x2 h.g21.c3816 (neg2 b77) b42 b41
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d10355 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 29 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u4x0 (d10353 v h) (neg2 b36) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b47 : v 47 := u5x2 h.g26.c4490 (neg2 b84) b49 b48 (neg2 b70)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b85 : v 85 := u4x3 h.g38.c7099 b5 (neg2 b75) b40
  exact u4x4 h.g29.c4889 (neg2 b61) b29 b83 (neg2 b85)

theorem d10356 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : v 43 := u4x0 (d10353 v h) (neg2 b36) b5 (neg2 b1)
  have b41 : v 41 := u4x0 (d10354 v h) (neg2 b43) (neg2 b36) (neg2 b1)
  have b6 : ¬ v 6 := u4x2 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b41)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b84 : ¬ v 84 := u5x0 (d10355 v h) b29 (neg2 b36) b5 (neg2 b1)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b61 : ¬ v 61 := u4x2 h.g15.c3046 b29 (neg2 b54) b64
  exact u4x4 h.g21.c3810 (neg2 b77) b42 b40 b61

theorem d10357 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b43 : v 43 := u4x0 (d10353 v h) (neg2 b36) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b41 : v 41 := u4x0 (d10354 v h) (neg2 b43) (neg2 b36) (neg2 b1)
  have b29 : v 29 := u4x0 (d10356 v h) (neg2 b36) b5 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b84 : ¬ v 84 := u5x3 (d9761 v h) b49 b35 b42 (neg2 b70)
  exact u4x4 h.g45.c8049 (neg2 b70) b48 b34 b84

theorem d10359 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 77 ∨ ¬ v 29 ∨ v 56 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b61 : ¬ v 61 := u5x0 h.g48.c8470 b35 (neg2 b77) b83 b90
  exact u4x4 h.g21.c3801 (neg2 b77) b42 (neg2 b55) b61

theorem d10360 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b29 : v 29 := u4x2 h.g31.c5139 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b6 : ¬ v 6 := u5x0 (d10359 v h) (neg2 b77) (neg2 b29) b56 (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b55 : v 55 := u5x2 h.g25.c4310 (neg2 b78) b43 b48 (neg2 b70)
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b89 : ¬ v 89 := u5x4 h.g39.c7202 (neg2 b57) b5 (neg2 b75) b83
  have b90 : v 90 := u5x4 h.g39.c7201 (neg2 b57) b5 (neg2 b75) b83
  have b42 : v 42 := u4x1 h.g47.c8323 (neg2 b55) b35 b89
  have b34 : v 34 := u4x1 h.g18.c3473 (neg2 b90) b56 (neg2 b68)
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b88 : ¬ v 88 := u5x4 h.g36.c6716 (neg2 b57) b4 (neg2 b74) b83
  have b81 : ¬ v 81 := u5x3 h.g35.c6529 (neg2 b50) b4 (neg2 b74) b89
  exact u4x4 h.g46.c8155 b28 b35 b81 b88

theorem d10361 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  exact u5x5 h.g39.c7202 (neg2 b57) b5 (neg2 b75) b83 (neg2 b89)

theorem d10362 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 35 ∨ v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b61 : v 61 := u8x0 (d9746 v h) b49 b35 b36 (neg2 b77) b29 (neg2 b70) b5
  exact u4x4 h.g15.c3048 b29 (neg2 b54) (neg2 b61) b35

theorem d10363 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b34 : v 34 := u5x0 (d10361 v h) (neg2 b6) b29 b5 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b77 : ¬ v 77 := u5x0 (d10362 v h) b35 b29 b5 (neg2 b1)
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b41 : v 41 := u4x3 h.g45.c8037 (neg2 b70) b48 b77
  have b42 : v 42 := u5x2 (d9761 v h) b49 b35 (neg2 b84) (neg2 b70)
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d10364 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 42 ∨ ¬ v 35 ∨ v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10363 v h) b29 b5 (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b40 : ¬ v 40 := u6x1 (d10302 v h) (neg2 b35) (neg2 b42) (neg2 b41) b64 b29
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b76 : v 76 := u5x2 h.g39.c7199 (neg2 b57) b5 b40 (neg2 b89)
  exact u4x4 h.g25.c4256 (neg2 b76) b48 b54 (neg2 b70)

theorem d10365 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10363 v h) b29 b5 (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b83 : ¬ v 83 := u4x0 h.g26.c4445 b48 b55 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 h.g26.c4472 b49 b55 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b76 : ¬ v 76 := u4x2 h.g45.c8040 (neg2 b70) b48 b84
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  exact u5x5 h.g39.c7193 (neg2 b57) b5 b76 b83 (neg2 b89)

theorem d10366 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10363 v h) b29 b5 (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b55 : v 55 := u4x0 (d10365 v h) b29 b5 (neg2 b1)
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  exact u5x5 h.g39.c7202 (neg2 b57) b5 (neg2 b75) b83 (neg2 b89)

theorem d10367 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u4x0 (d10363 v h) b29 b5 (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b55 : v 55 := u4x0 (d10365 v h) b29 b5 (neg2 b1)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b42 : v 42 := u4x0 (d10366 v h) b29 b5 (neg2 b1)
  have b35 : ¬ v 35 := u6x2 (d10364 v h) (neg2 b55) (neg2 b42) b29 b5 (neg2 b1)
  have b77 : ¬ v 77 := u5x0 (d10362 v h) b35 b29 b5 (neg2 b1)
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  have b76 : v 76 := u5x2 h.g39.c7193 (neg2 b57) b5 b83 (neg2 b89)
  exact u4x4 h.g25.c4256 (neg2 b76) b48 b54 (neg2 b70)

theorem d10368 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 42 ∨ ¬ v 29 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  exact u4x4 h.g45.c8055 (neg2 b70) b48 b34 b41

theorem d10369 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 64 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b29 : v 29 := u3x0 (d10367 v h) b5 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b47 : v 47 := u5x2 h.g26.c4490 (neg2 b84) b49 b48 (neg2 b70)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b62 : ¬ v 62 := u4x2 h.g19.c3532 b36 (neg2 b55) b64
  exact u4x4 h.g17.c3324 (neg2 b84) b35 b33 b62

theorem d10370 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b29 : v 29 := u3x0 (d10367 v h) b5 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b36 : ¬ v 36 := u3x0 (d10357 v h) b5 (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b84 : ¬ v 84 := u4x0 (d10369 v h) b64 b5 (neg2 b1)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b56 : ¬ v 56 := u5x2 h.g25.c4292 (neg2 b77) b49 b48 (neg2 b70)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  exact u5x5 h.g21.c3821 (neg2 b85) b36 b56 (neg2 b62) (neg2 b69)

theorem d10371 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : v 43 := u3x0 (d10360 v h) b5 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b29 : v 29 := u3x0 (d10367 v h) b5 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b6 : v 6 := u3x0 (d10370 v h) b5 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b42 : ¬ v 42 := u4x1 (d10368 v h) (neg2 b6) (neg2 b29) (neg2 b1)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  exact u5x5 (d9761 v h) b49 b35 b42 (neg2 b84) (neg2 b70)

theorem d10373 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 36 ∨ ¬ v 1 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u5x1 (d10341 v h) (neg2 b36) b43 (neg2 b5) (neg2 b1)
  exact u4x4 (d10351 v h) (neg2 b6) b43 (neg2 b36) (neg2 b1)

theorem d10374 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x0 (d10371 v h) (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b43 : v 43 := u4x0 (d10373 v h) (neg2 b36) (neg2 b1) (neg2 b5)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  exact u5x5 h.g25.c4301 (neg2 b77) b49 b47 b48 (neg2 b70)

theorem d10375 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 49 ∨ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u5x0 h.g25.c4301 b49 b47 b48 (neg2 b70)
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  exact u4x4 h.g45.c8031 (neg2 b70) b48 b77 b84

theorem d10376 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b5 : v 5 := u2x0 (d10371 v h) (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  exact u4x4 (d10375 v h) b47 b49 b48 (neg2 b70)

theorem d10377 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected z)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b7 : v 7 := u2x0 (d10266 v h) (neg2 b1)
  have b48 : ¬ v 48 := u2x0 (d10350 v h) (neg2 b1)
  have b5 : v 5 := u2x0 (d10371 v h) (neg2 b1)
  have b36 : ¬ v 36 := u2x0 (d10374 v h) (neg2 b1)
  have b43 : ¬ v 43 := u2x0 (d10376 v h) (neg2 b1)
  have b47 : v 47 := u4x1 h.g23.c4031 b43 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b29 : v 29 := u4x2 h.g31.c5139 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b6 : ¬ v 6 := u5x0 (d10359 v h) (neg2 b77) (neg2 b29) b56 (neg2 b1)
  exact u5x5 (d10344 v h) b49 b6 b43 (neg2 b5) (neg2 b1)

theorem d10378 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 7 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u4x3 h.g7.c897 (neg2 b84) b7 b5
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b78 : ¬ v 78 := u5x3 h.g27.c4587 (neg2 b50) b1 (neg2 b71) b43
  have b75 : v 75 := u5x2 h.g46.c8169 (neg2 b50) b7 (neg2 b84) b49
  have b85 : ¬ v 85 := u5x0 h.g17.c3334 b29 b56 (neg2 b61) b70
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d10379 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 68 ∨ v 7 ∨ v 49 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u5x0 h.g5.c544 b1 b5 (neg2 b57) b68
  have b78 : ¬ v 78 := u5x0 h.g6.c735 b1 b5 (neg2 b57) b7
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d10380 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u7x0 (d10378 v h) b7 b43 b49 b29 b5 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4971 b1 b29 b84 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b57 : ¬ v 57 := u5x0 (d10379 v h) b68 b7 b49 b5
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b33 : v 33 := u4x1 h.g15.c3052 b29 b57 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3043 b29 b57 b64
  have b82 : v 82 := u5x3 h.g27.c4593 (neg2 b50) b1 b29 b43
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b62 : v 62 := u5x3 h.g6.c831 (neg2 b82) b5 (neg2 b50) b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b41 : v 41 := u4x1 h.g21.c3787 (neg2 b76) b40 b68
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  exact u4x4 h.g12.c2404 b22 b26 b57 b64

theorem d10382 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 84 ∨ v 34 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b82 : v 82 := u5x3 h.g27.c4593 (neg2 b50) b1 b29 b43
  have b33 : v 33 := u4x1 h.g38.c7105 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b61 : v 61 := u5x3 h.g24.c4116 (neg2 b71) b43 b54 b49
  have b62 : v 62 := u4x3 h.g26.c4467 (neg2 b84) b49 b55
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  exact u5x5 (d10180 v h) b89 (neg2 b76) (neg2 b83) b34 b41

theorem d10383 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 34 ∨ v 41 ∨ v 43 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : ¬ v 85 := u5x0 h.g7.c922 b1 b5 (neg2 b57) b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b78 : ¬ v 78 := u5x3 h.g29.c4785 (neg2 b57) b1 b29 b43
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b68 : ¬ v 68 := u4x3 h.g17.c3284 (neg2 b83) b34 b55
  exact u5x5 h.g5.c544 (neg2 b71) b1 b5 (neg2 b57) b68

theorem d10384 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b57 : ¬ v 57 := u7x0 (d10383 v h) b34 b41 b43 b29 b5 b70
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b84 : ¬ v 84 := u11x1 (d10382 v h) b57 b34 b41 (neg2 b35) (neg2 b42) b43 b49 b29 b5 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b82 : v 82 := u5x3 h.g27.c4593 (neg2 b50) b1 b29 b43
  have b78 : ¬ v 78 := u5x3 h.g27.c4596 (neg2 b50) b1 b29 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b33 : v 33 := u4x1 h.g38.c7105 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b61 : v 61 := u5x3 h.g4.c541 (neg2 b71) b1 b5 b68
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u5x0 h.g44.c7816 b41 b75 (neg2 b83) b89
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d10385 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 85 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b78 : ¬ v 78 := u4x2 h.g31.c5082 (neg2 b68) b29 b43
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b57 : ¬ v 57 := u5x0 h.g39.c7200 b5 b76 b40 b47
  exact u4x4 h.g23.c4026 b43 b47 b57 b49

theorem d10386 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 6 ∨ ¬ v 48 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : v 41 := u10x0 (d10385 v h) b85 b6 (neg2 b35) (neg2 b42) b43 b49 b29 b5 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b57 : ¬ v 57 := u5x0 h.g29.c4782 b1 b29 b83 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4596 b1 b29 (neg2 b78) b43
  exact u4x4 h.g22.c4008 b43 b50 b57 b49

theorem d10387 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 48 ∨ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : v 7 := u10x0 (d10380 v h) (neg2 b35) (neg2 b42) b43 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10384 v h) (neg2 b7) (neg2 b35) (neg2 b42) b43 b49 b29 b5 b70
  have b85 : ¬ v 85 := u5x0 h.g7.c925 b1 b5 b6 b70
  exact u9x9 (d10386 v h) b85 b6 (neg2 b48) (neg2 b35) (neg2 b42) b43 b49 b29 b5

theorem d10388 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 35 ∨ v 43 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4785 b1 b29 (neg2 b78) b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4596 b1 b29 (neg2 b78) b43
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d10389 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 78 ∨ v 35 ∨ v 43 ∨ v 49 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g48.c8484 b35 (neg2 b84) b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  have b85 : ¬ v 85 := u5x0 h.g7.c919 b1 b5 b63 b70
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d10390 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 41 ∨ v 35 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b84 : ¬ v 84 := u7x0 (d10389 v h) b78 b35 b43 b49 b5 b70
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b61 : v 61 := u5x3 h.g4.c532 (neg2 b71) b1 (neg2 b50) b68
  have b63 : ¬ v 63 := u5x3 h.g24.c4119 (neg2 b71) b43 b54 b49
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b89 : ¬ v 89 := u5x0 h.g8.c1009 b5 b56 b63 b70
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  exact u5x5 h.g44.c7816 (neg2 b55) b41 b75 (neg2 b83) b89

theorem d10391 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 68 ∨ v 78 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : ¬ v 85 := u5x0 h.g7.c922 b1 b5 (neg2 b57) b70
  have b71 : ¬ v 71 := u5x0 h.g5.c544 b1 b5 (neg2 b57) b68
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d10392 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 43 ∨ ¬ v 48 ∨ v 70 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u9x0 (d10387 v h) (neg2 b42) (neg2 b48) b43 b49 (neg2 b36) b29 b5 b70
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b84 : ¬ v 84 := u7x0 (d10389 v h) b78 b35 b43 b49 b5 b70
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b57 : ¬ v 57 := u5x0 (d10391 v h) b68 b78 b5 b70
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b41 : v 41 := u9x1 (d10390 v h) b57 b35 b43 b49 b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  exact u5x5 h.g17.c3337 (neg2 b85) b29 b56 b34 b70

theorem d10393 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b84 : ¬ v 84 := u7x0 (d10378 v h) b7 b43 b49 b29 b5 b70
  have b68 : ¬ v 68 := u5x0 h.g30.c5061 b29 b77 b84 b43
  have b57 : ¬ v 57 := u5x3 h.g5.c544 (neg2 b71) b1 b5 b68
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b78 : ¬ v 78 := u4x2 h.g29.c4893 (neg2 b61) b29 b43
  have b85 : ¬ v 85 := u5x0 h.g17.c3334 b29 b56 (neg2 b61) b70
  have b75 : v 75 := u5x2 h.g46.c8172 (neg2 b50) b7 b42 b49
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d10394 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 84 ∨ v 34 ∨ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b82 : v 82 := u5x3 h.g27.c4593 (neg2 b50) b1 b29 b43
  have b78 : ¬ v 78 := u5x3 h.g27.c4596 (neg2 b50) b1 b29 b43
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b55 : ¬ v 55 := u5x0 h.g47.c8304 b42 b75 (neg2 b84) b49
  have b62 : v 62 := u4x3 h.g26.c4467 (neg2 b84) b49 b55
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b91 : ¬ v 91 := u5x0 h.g22.c3982 b42 b56 (neg2 b62) b70
  have b41 : v 41 := u8x4 (d10268 v h) (neg2 b62) b34 (neg2 b84) b49 b29 b42 b5
  have b64 : ¬ v 64 := u5x0 h.g40.c7384 b5 b77 (neg2 b82) b91
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b61 : v 61 := u5x3 h.g24.c4116 (neg2 b71) b43 b54 b49
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  exact u4x4 h.g29.c4890 (neg2 b61) b29 b83 b43

theorem d10395 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 34 ∨ ¬ v 48 ∨ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u10x0 (d10394 v h) (neg2 b84) b34 b42 b43 b49 b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u5x0 h.g7.c922 b1 b5 (neg2 b57) b70
  have b78 : ¬ v 78 := u5x3 h.g29.c4785 (neg2 b57) b1 b29 b43
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b68 : v 68 := u5x1 (d10391 v h) (neg2 b57) b78 b5 b70
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b55 : v 55 := u4x2 h.g17.c3284 (neg2 b83) b34 (neg2 b68)
  exact u5x5 h.g47.c8304 (neg2 b55) b42 b75 (neg2 b84) b49

theorem d10396 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 35 ∨ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u8x0 (d10392 v h) b43 (neg2 b48) b70 b49 (neg2 b36) b29 b5
  have b7 : v 7 := u7x0 (d10393 v h) b42 b43 b49 b29 b5 b70
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b84 : ¬ v 84 := u9x0 (d10395 v h) b34 (neg2 b48) b42 b43 b49 b29 b5 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4971 b1 b29 b84 b43
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b78 : ¬ v 78 := u5x3 h.g27.c4596 (neg2 b50) b1 b29 b43
  have b57 : ¬ v 57 := u5x0 (d10391 v h) b68 b78 b5 b70
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b61 : v 61 := u5x3 h.g4.c532 (neg2 b71) b1 (neg2 b50) b68
  have b63 : ¬ v 63 := u5x3 h.g24.c4119 (neg2 b71) b43 b54 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b41 : v 41 := u5x1 h.g45.c8020 (neg2 b69) b34 b84 b91
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7522 (neg2 b69) b40 b91
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  have b88 : v 88 := u4x3 h.g43.c7672 b27 b34 (neg2 b83)
  have b25 : v 25 := u5x1 h.g14.c2950 (neg2 b88) b26 b27 b70
  have b22 : v 22 := u5x1 h.g12.c2473 (neg2 b71) b54 b27 b68
  have b39 : v 39 := u5x1 h.g22.c3898 (neg2 b88) b56 b63 b70
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d10397 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 34 ∨ v 6 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b47 : v 47 := u4x1 h.g23.c4026 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b82 : v 82 := u5x3 h.g27.c4593 (neg2 b50) b1 b29 b43
  have b64 : ¬ v 64 := u5x4 h.g6.c836 (neg2 b82) b5 (neg2 b50) b6
  exact u4x4 h.g15.c3052 b29 b33 b57 b64

theorem d10398 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 6 ∨ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : ¬ v 85 := u5x0 h.g7.c925 b1 b5 b6 b70
  have b34 : v 34 := u9x1 (d10395 v h) (neg2 b84) (neg2 b48) b42 b43 b49 b29 b5 b70
  have b57 : v 57 := u8x0 (d10397 v h) (neg2 b34) b6 b43 b49 b29 b5 (neg2 b48)
  have b78 : ¬ v 78 := u5x3 h.g29.c4785 (neg2 b57) b1 b29 b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b55 : ¬ v 55 := u5x0 h.g47.c8304 b42 b75 (neg2 b84) b49
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d10399 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 42 ∨ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : ¬ v 85 := u5x0 h.g7.c925 b1 b5 b6 b70
  have b84 : ¬ v 84 := u9x0 (d10398 v h) b6 b42 b43 b49 b29 b5 b70 (neg2 b48)
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b71 : ¬ v 71 := u5x0 h.g5.c547 b1 b5 b6 b68
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u5x5 h.g25.c4323 (neg2 b78) b43 b47 b62 b49

theorem d10400 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 49 ∨ ¬ v 48 ∨ v 70 ∨ v 5 ∨ ¬ v 36 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u8x0 (d10392 v h) b43 (neg2 b48) b70 b49 (neg2 b36) b29 b5
  have b6 : v 6 := u8x0 (d10399 v h) b42 b43 b49 b29 b5 b70 (neg2 b48)
  have b35 : ¬ v 35 := u9x1 (d10396 v h) (neg2 b6) b43 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  have b85 : ¬ v 85 := u5x0 h.g7.c919 b1 b5 b63 b70
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d10401 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g46.c8169 b7 b75 (neg2 b84) b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  exact u4x4 h.g21.c3787 (neg2 b76) b41 b40 b68

theorem d10402 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 61 ∨ ¬ v 84 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g17.c3334 (neg2 b85) b29 (neg2 b61) b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  exact u4x4 h.g26.c4479 (neg2 b84) b49 (neg2 b56) (neg2 b63)

theorem d10403 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b85 : ¬ v 85 := u7x0 (d10402 v h) (neg2 b61) (neg2 b84) b49 b29 b5 b70
  have b78 : v 78 := u11x1 (d10401 v h) b85 b7 (neg2 b84) (neg2 b35) (neg2 b42) b41 b49 b29 b5 b70
  have b90 : v 90 := u5x4 h.g29.c4882 (neg2 b61) b29 (neg2 b71) (neg2 b78)
  have b55 : ¬ v 55 := u5x2 h.g22.c3964 (neg2 b90) b41 (neg2 b62) b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  exact u5x5 h.g16.c3145 (neg2 b78) b29 b55 (neg2 b61) b69

theorem d10404 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ ¬ v 84 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : v 7 := u9x0 (d10403 v h) (neg2 b84) (neg2 b35) (neg2 b42) b41 b49 b29 b5 b70
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b56 : ¬ v 56 := u4x0 h.g47.c8331 b49 b75 (neg2 b84)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b63 : ¬ v 63 := u4x3 h.g26.c4470 (neg2 b84) b49 b55
  have b62 : v 62 := u4x3 h.g26.c4467 (neg2 b84) b49 b55
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b69 : ¬ v 69 := u4x3 h.g21.c3770 (neg2 b76) b41 b54
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b82 : v 82 := u5x3 h.g27.c4582 (neg2 b50) b1 (neg2 b71) b89
  have b28 : v 28 := u5x1 h.g15.c3007 (neg2 b91) b56 b63 b70
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  exact u5x5 h.g14.c2770 (neg2 b82) b26 b55 b27 b69

theorem d10405 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 34 ∨ ¬ v 84 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  exact u4x4 h.g26.c4479 (neg2 b84) b49 (neg2 b56) (neg2 b63)

theorem d10406 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 78 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b33 : v 33 := u4x1 h.g15.c3059 b29 b34 (neg2 b68)
  have b55 : v 55 := u5x2 h.g16.c3149 (neg2 b78) b29 b34 (neg2 b68)
  have b89 : v 89 := u5x4 h.g27.c4594 (neg2 b50) b1 b29 (neg2 b78)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  exact u5x5 h.g22.c3940 (neg2 b89) b40 (neg2 b55) b41 b70

theorem d10407 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x2 h.g22.c3976 (neg2 b90) b41 b70
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10408 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : v 7 := u9x0 (d10403 v h) (neg2 b84) (neg2 b35) (neg2 b42) b41 b49 b29 b5 b70
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b85 : ¬ v 85 := u7x0 (d10405 v h) b34 (neg2 b84) b49 b29 b5 b70
  have b78 : v 78 := u11x1 (d10404 v h) b85 (neg2 b84) (neg2 b6) (neg2 b35) (neg2 b42) b41 b49 b29 b5 b70
  have b68 : ¬ v 68 := u8x0 (d10406 v h) (neg2 b78) b34 (neg2 b35) (neg2 b42) b41 b29 b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b57 : ¬ v 57 := u5x0 h.g29.c4783 b1 b29 (neg2 b78) b90
  have b71 : ¬ v 71 := u5x0 h.g4.c541 b1 b5 b61 b68
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8331 b49 b75 (neg2 b84)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b69 : v 69 := u5x4 h.g16.c3166 (neg2 b78) b29 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b91 : v 91 := u5x4 h.g30.c4954 (neg2 b64) b1 b77 (neg2 b78)
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b21 : v 21 := u5x1 h.g12.c2359 (neg2 b91) b56 b63 b70
  have b38 : v 38 := u4x1 h.g34.c6199 (neg2 b62) b76 b90
  have b15 : ¬ v 15 := u4x0 h.g2.c279 (neg2 b36) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b17 : ¬ v 17 := u4x0 h.g2.c288 (neg2 b38) (neg2 b21) (neg2 b42)
  have b87 : v 87 := u4x3 h.g27.c4540 b15 b29 (neg2 b78)
  exact u5x5 h.g12.c2275 (neg2 b87) b17 b19 b20 b70

theorem d10409 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 83 ∨ v 90 ∨ v 89 ∨ v 40 ∨ v 75 ∨ v 7 ∨ v 84 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b76 : ¬ v 76 := u5x1 (d10180 v h) b89 (neg2 b83) b34 b41
  have b91 : v 91 := u5x4 h.g45.c8020 (neg2 b69) b41 b34 b84
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b53 : v 53 := u4x1 h.g23.c4092 b46 (neg2 b63) b49
  have b25 : v 25 := u5x1 h.g35.c6600 (neg2 b53) b75 b82 b46
  have b22 : v 22 := u5x1 h.g28.c4672 (neg2 b53) b29 b82 b89
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d10410 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ v 7 ∨ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b33 : v 33 := u8x0 (d10067 v h) b85 b29 (neg2 b43) b84 b57 (neg2 b36) b5
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b34 : v 34 := u14x0 (d10409 v h) (neg2 b83) b90 b89 b40 b75 b7 b84 b41 (neg2 b43) b49 (neg2 b36) b29 b5
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b64 : ¬ v 64 := u5x0 h.g40.c7383 b5 b77 b84 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b20 : v 20 := u4x1 h.g11.c2149 (neg2 b83) b55 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c299 (neg2 b43) (neg2 b20) (neg2 b48)
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  exact u4x4 h.g10.c1756 b15 b19 b57 b64

theorem d10411 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 7 ∨ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b85 : v 85 := u12x0 (d10410 v h) b78 b7 b84 (neg2 b35) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b54 : ¬ v 54 := u5x2 h.g17.c3343 (neg2 b85) b29 (neg2 b61) b70
  have b33 : v 33 := u5x2 h.g18.c3352 (neg2 b85) b29 (neg2 b61) b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b50 : v 50 := u4x1 h.g15.c3034 b29 b57 b64
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b82 : v 82 := u5x3 h.g27.c4583 (neg2 b50) b1 (neg2 b71) (neg2 b85)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b62 : v 62 := u5x3 h.g6.c831 (neg2 b82) b5 (neg2 b50) b7
  exact u5x5 h.g40.c7330 (neg2 b62) b40 b76 (neg2 b82) b90

theorem d10412 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 78 ∨ v 7 ∨ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 43 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b33 : v 33 := u8x0 (d10067 v h) b85 b29 (neg2 b43) b84 b57 (neg2 b36) b5
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  exact u5x5 h.g4.c543 (neg2 b71) b1 b5 b61 b7

theorem d10413 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b78 : v 78 := u11x0 (d10411 v h) b7 b84 (neg2 b35) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b85 : v 85 := u12x0 (d10412 v h) (neg2 b78) b7 b84 (neg2 b35) (neg2 b42) b41 (neg2 b43) (neg2 b36) b29 b5 b70
  have b50 : ¬ v 50 := u5x0 h.g27.c4595 b1 b29 (neg2 b78) (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4970 b1 b29 b84 (neg2 b85)
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d10414 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 85 ∨ v 78 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d10415 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b88 : ¬ v 88 := u5x0 h.g22.c3922 b39 b40 b41 b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b61 : ¬ v 61 := u5x0 h.g29.c4879 b29 (neg2 b71) b83 b90
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  exact u5x5 h.g12.c2469 (neg2 b71) b22 b54 b61 b28

theorem d10416 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b84 : ¬ v 84 := u11x0 (d10408 v h) (neg2 b6) (neg2 b35) (neg2 b42) b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b7 : v 7 := u10x0 (d10413 v h) b84 (neg2 b35) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4970 b1 b29 b84 (neg2 b85)
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b50 : v 50 := u4x1 h.g15.c3034 b29 b57 b64
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b46 : v 46 := u4x0 h.g23.c4101 (neg2 b56) (neg2 b63) b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  exact u5x5 h.g35.c6523 (neg2 b50) b4 b75 b39 b89

theorem d10417 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b84 : ¬ v 84 := u11x0 (d10408 v h) (neg2 b6) (neg2 b35) (neg2 b42) b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b7 : v 7 := u10x0 (d10413 v h) b84 (neg2 b35) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b85 : ¬ v 85 := u10x0 (d10416 v h) (neg2 b6) (neg2 b35) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u12x1 (d10415 v h) b85 (neg2 b7) (neg2 b6) (neg2 b35) (neg2 b42) b41 (neg2 b43) b29 b5 b70 (neg2 b48)
  have b68 : ¬ v 68 := u8x0 (d10406 v h) (neg2 b78) b34 (neg2 b35) (neg2 b42) b41 b29 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b57 : ¬ v 57 := u5x0 h.g29.c4783 b1 b29 (neg2 b78) b90
  have b71 : ¬ v 71 := u5x0 h.g4.c541 b1 b5 b61 b68
  have b33 : v 33 := u8x0 (d10067 v h) b85 b29 (neg2 b43) b84 b57 (neg2 b36) b5
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10419 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 68 ∨ v 90 ∨ v 89 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4783 b1 b29 (neg2 b78) b90
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d10420 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10417 v h) (neg2 b35) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u5x0 h.g7.c925 b1 b5 b6 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b78 : ¬ v 78 := u5x0 (d10419 v h) (neg2 b68) b90 b89 b29
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b57 : ¬ v 57 := u5x0 h.g39.c7198 b5 b76 b40 b90
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d10421 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 6 ∨ ¬ v 71 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g48.c8484 b35 (neg2 b84) b49
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b21 : v 21 := u4x0 h.g46.c8133 b35 (neg2 b84) b49
  have b64 : ¬ v 64 := u5x4 h.g4.c542 (neg2 b71) b1 b5 b61
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g3.c342 (neg2 b36) (neg2 b28) (neg2 b42)
  have b15 : ¬ v 15 := u4x0 h.g2.c279 (neg2 b36) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b26 : v 26 := u4x1 h.g12.c2410 b22 b27 b64
  have b19 : v 19 := u4x1 h.g10.c1762 b15 b20 b64
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d10422 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 91 ∨ v 63 ∨ v 89 ∨ ¬ v 50 ∨ v 34 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 7 ∨ v 78 ∨ v 41 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b81 : ¬ v 81 := u5x3 h.g35.c6520 (neg2 b50) b4 b75 b89
  have b88 : ¬ v 88 := u5x0 h.g8.c1000 b4 b5 b63 b70
  have b28 : v 28 := u4x0 h.g46.c8138 b74 b81 (neg2 b91)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d10423 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 34 ∨ v 84 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u5x0 h.g29.c4879 b29 (neg2 b71) b83 b90
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b91 : v 91 := u5x4 h.g31.c5068 (neg2 b68) b29 (neg2 b71) b84
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b4 : v 4 := u13x0 (d10422 v h) (neg2 b91) b63 b89 (neg2 b50) b34 (neg2 b6) b85 (neg2 b7) b78 b41 b5 b70
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u4x4 h.g36.c6687 (neg2 b56) b46 b75 b39

theorem d10424 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 47 ∨ ¬ v 50 ∨ v 34 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b82 : v 82 := u5x3 h.g47.c8327 (neg2 b56) b49 b75 (neg2 b91)
  have b63 : ¬ v 63 := u5x3 h.g26.c4425 (neg2 b82) b47 (neg2 b56) b49
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b4 : v 4 := u13x0 (d10422 v h) (neg2 b91) b63 b89 (neg2 b50) b34 (neg2 b6) b85 (neg2 b7) b78 b41 b5 b70
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u4x4 h.g36.c6687 (neg2 b56) b46 b75 b39

theorem d10425 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b84 : ¬ v 84 := u9x0 (d10421 v h) (neg2 b6) (neg2 b71) (neg2 b7) b35 (neg2 b42) b49 (neg2 b36) b5
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b40 : v 40 := u14x0 (d10423 v h) b34 b84 (neg2 b6) b85 b78 b35 (neg2 b42) b41 b49 b29 b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b91 : ¬ v 91 := u14x0 (d10424 v h) b47 (neg2 b50) b34 (neg2 b6) b85 b78 b35 (neg2 b42) b41 b49 b5 b70 (neg2 b48)
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b61 : v 61 := u5x3 h.g4.c541 (neg2 b71) b1 b5 b68
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b90 : ¬ v 90 := u5x4 h.g44.c7817 (neg2 b55) b41 b75 (neg2 b83)
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b31 : v 31 := u4x1 h.g34.c6190 (neg2 b61) b38 b90
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d10426 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 63 ∨ ¬ v 50 ∨ ¬ v 91 ∨ v 89 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 7 ∨ v 78 ∨ v 41 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b81 : ¬ v 81 := u5x3 h.g35.c6520 (neg2 b50) b4 b75 b89
  have b88 : ¬ v 88 := u5x0 h.g8.c1000 b4 b5 b63 b70
  have b28 : v 28 := u4x0 h.g46.c8138 b74 b81 (neg2 b91)
  have b27 : v 27 := u4x0 h.g43.c7657 b74 b41 b88
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d10427 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 91 ∨ v 89 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ v 35 ∨ ¬ v 42 ∨ v 41 ∨ v 49 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b82 : v 82 := u5x3 h.g27.c4573 (neg2 b50) b1 b75 b89
  have b63 : ¬ v 63 := u4x2 h.g26.c4434 (neg2 b82) b47 b49
  have b56 : v 56 := u5x2 h.g18.c3493 (neg2 b91) b35 b63 b70
  have b4 : v 4 := u12x0 (d10426 v h) b63 (neg2 b50) (neg2 b91) b89 (neg2 b6) b85 (neg2 b7) b78 b41 b5 b70
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c80 (neg2 b4) (neg2 b6) (neg2 b34)
  exact u4x4 h.g36.c6705 (neg2 b56) b46 b32 b39

theorem d10428 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 40 ∨ ¬ v 34 ∨ v 84 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ v 35 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b64 : ¬ v 64 := u5x4 h.g4.c542 (neg2 b71) b1 b5 b61
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b91 : v 91 := u5x4 h.g31.c5068 (neg2 b68) b29 (neg2 b71) b84
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b50 : ¬ v 50 := u14x0 (d10427 v h) (neg2 b91) b89 (neg2 b34) (neg2 b6) b85 b78 b35 (neg2 b42) b41 b49 b5 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b83 : v 83 := u5x3 h.g29.c4780 (neg2 b57) b1 b29 b90
  have b27 : v 27 := u4x1 h.g14.c2797 (neg2 b83) b55 b69
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c334 (neg2 b33) (neg2 b27) (neg2 b34)
  exact u5x5 h.g12.c2487 (neg2 b71) b22 b26 b61 b28

theorem d10429 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 34 ∨ v 84 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ v 35 ∨ ¬ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : v 61 := u16x0 (d10428 v h) b40 (neg2 b34) b84 (neg2 b6) b85 b78 b35 (neg2 b42) b41 (neg2 b43) b49 b29 b5 b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b82 : v 82 := u5x3 h.g27.c4573 (neg2 b50) b1 b75 b89
  have b91 : ¬ v 91 := u14x1 (d10427 v h) (neg2 b50) b89 (neg2 b34) (neg2 b6) b85 b78 b35 (neg2 b42) b41 b49 b5 b70 (neg2 b48)
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  exact u5x5 h.g21.c3766 (neg2 b76) b41 b54 (neg2 b62) b68

theorem d10430 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 90 ∨ ¬ v 57 ∨ ¬ v 91 ∨ v 35 ∨ v 41 ∨ v 49 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x2 h.g19.c3504 (neg2 b91) b35 b63
  have b56 : v 56 := u5x2 h.g18.c3493 (neg2 b91) b35 b63 b70
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b69 : v 69 := u4x3 h.g6.c841 (neg2 b82) b5 (neg2 b57)
  have b76 : v 76 := u5x2 h.g39.c7195 (neg2 b57) b5 (neg2 b82) b90
  exact u4x4 h.g21.c3770 (neg2 b76) b41 b54 (neg2 b69)

theorem d10431 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d10432 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 45 ∨ ¬ v 40 ∨ v 47 ∨ v 84 ∨ ¬ v 71 ∨ v 75 ∨ ¬ v 33 ∨ v 35 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x2 h.g23.c4083 b45 b47 b49
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b91 : v 91 := u5x4 h.g31.c5068 (neg2 b68) b29 (neg2 b71) b84
  have b31 : v 31 := u5x1 h.g34.c6357 (neg2 b68) b77 b84 b45
  have b56 : v 56 := u5x2 h.g18.c3493 (neg2 b91) b35 b63 b70
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  exact u4x4 h.g33.c6039 (neg2 b56) b45 b75 b38

theorem d10433 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 85 ∨ v 78 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b84 : ¬ v 84 := u9x0 (d10421 v h) (neg2 b6) (neg2 b71) (neg2 b7) b35 (neg2 b42) b49 (neg2 b36) b5
  have b34 : v 34 := u11x0 (d10425 v h) (neg2 b6) b85 b78 (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b40 : v 40 := u15x0 (d10429 v h) (neg2 b34) b84 (neg2 b6) b85 b78 b35 (neg2 b42) b41 (neg2 b43) b49 b29 b5 b70 (neg2 b48)
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4083 b45 b47 b49
  have b59 : v 59 := u4x2 h.g23.c4080 b45 b47 b49
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b61 : v 61 := u13x0 (d10432 v h) b45 (neg2 b40) b47 b84 (neg2 b71) b75 (neg2 b33) b35 b49 b29 b5 b70
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b82 : v 82 := u5x3 h.g27.c4573 (neg2 b50) b1 b75 b89
  have b91 : ¬ v 91 := u14x1 (d10427 v h) (neg2 b50) b89 (neg2 b34) (neg2 b6) b85 b78 b35 (neg2 b42) b41 b49 b5 b70 (neg2 b48)
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b76 : ¬ v 76 := u5x0 h.g21.c3766 b41 b54 (neg2 b62) b68
  have b15 : v 15 := u5x1 h.g10.c1822 (neg2 b71) b54 (neg2 b59) b68
  have b19 : v 19 := u5x1 h.g39.c7251 (neg2 b59) b76 (neg2 b82) b47
  exact u4x4 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b19) (neg2 b40)

theorem d10434 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : ¬ v 6 := u10x0 (d10433 v h) b85 b78 (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b82 : ¬ v 82 := u5x3 h.g39.c7195 (neg2 b57) b5 b76 b90
  have b83 : v 83 := u5x3 h.g29.c4780 (neg2 b57) b1 b29 b90
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b91 : v 91 := u4x3 h.g45.c8008 (neg2 b69) b41 b77
  have b63 : v 63 := u5x3 h.g18.c3493 (neg2 b91) b35 b56 b70
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b46 : v 46 := u4x0 h.g24.c4110 b47 (neg2 b63) b49
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b3 : v 3 := u5x1 h.g33.c6064 (neg2 b57) b76 b38 b90
  have b4 : v 4 := u5x1 h.g36.c6712 (neg2 b57) b76 b39 b90
  exact u4x4 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4) (neg2 b46)

theorem d10435 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 35 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b82 : v 82 := u5x3 h.g27.c4592 (neg2 b50) b1 b29 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b47 : v 47 := u4x1 h.g26.c4434 (neg2 b82) (neg2 b63) b49
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  exact u4x4 h.g44.c7819 (neg2 b55) b41 b75 b89

theorem d10436 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 84 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u8x0 (d10435 v h) b35 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u9x1 (d10434 v h) b85 (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b55 : v 55 := u5x2 h.g16.c3150 (neg2 b78) b29 b34 b35
  have b89 : v 89 := u5x4 h.g27.c4594 (neg2 b50) b1 b29 (neg2 b78)
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b40 : v 40 := u4x1 h.g22.c3949 (neg2 b89) b41 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4434 b47 (neg2 b63) b49
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b71 : v 71 := u4x1 h.g33.c5794 b3 b38 b85
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  exact u5x5 h.g4.c541 (neg2 b71) b1 b5 b61 b68

theorem d10437 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 68 ∨ ¬ v 78 ∨ v 41 ∨ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  exact u5x5 (d10419 v h) (neg2 b78) (neg2 b68) b90 b89 b29

theorem d10438 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 71 ∨ v 45 ∨ v 84 ∨ ¬ v 78 ∨ v 35 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b40 : v 40 := u6x0 (d10437 v h) (neg2 b68) (neg2 b78) b41 b29 b70
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  exact u13x13 (d10432 v h) b61 b45 (neg2 b40) b47 b84 (neg2 b71) b75 (neg2 b33) b35 b49 b29 b5 b70

theorem d10439 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 45 ∨ v 70 ∨ v 84 ∨ ¬ v 78 ∨ v 35 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u13x0 (d10438 v h) (neg2 b71) b45 b84 (neg2 b78) b35 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b90 : v 90 := u5x4 h.g29.c4882 (neg2 b61) b29 (neg2 b71) (neg2 b78)
  have b55 : v 55 := u5x2 h.g16.c3147 (neg2 b78) b29 (neg2 b61) b35
  exact u4x4 h.g22.c3967 (neg2 b90) b41 (neg2 b55) b70

theorem d10440 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u8x0 (d10435 v h) b35 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u9x1 (d10434 v h) b85 (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u10x0 (d10436 v h) b84 (neg2 b6) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b71 : ¬ v 71 := u12x0 (d10439 v h) b45 b70 b84 (neg2 b78) b35 b41 (neg2 b43) b49 (neg2 b36) b29 b5
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4083 b45 b47 b49
  have b57 : ¬ v 57 := u5x0 h.g29.c4783 b1 b29 (neg2 b78) b90
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  exact u5x5 h.g27.c4594 (neg2 b50) b1 b29 (neg2 b78) b89

theorem d10441 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u8x0 (d10435 v h) b35 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u9x1 (d10434 v h) b85 (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b84 : v 84 := u9x0 (d10440 v h) (neg2 b6) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b7 : v 7 := u4x0 h.g46.c8079 b35 (neg2 b84) b49
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g3.c342 (neg2 b36) (neg2 b28) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  have b64 : ¬ v 64 := u5x0 h.g30.c4972 b1 b29 (neg2 b78) b91
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d10442 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b35 : ¬ v 35 := u8x0 (d10420 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u8x0 (d10435 v h) b35 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b78 : v 78 := u9x1 (d10434 v h) b85 (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10441 v h) (neg2 b42) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  exact u5x5 (d10419 v h) (neg2 b78) (neg2 b68) b90 b89 b29

theorem d10443 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u7x0 (d10442 v h) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b85 : ¬ v 85 := u8x0 (d10435 v h) b35 b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  exact u5x5 h.g4.c541 (neg2 b71) b1 b5 b61 b68

theorem d10444 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 6 ∨ v 85 ∨ v 78 ∨ ¬ v 35 ∨ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b64 : ¬ v 64 := u5x0 h.g30.c4969 b1 b29 b84 b91
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b57 : ¬ v 57 := u5x0 (d10391 v h) b68 b78 b5 b70
  have b61 : v 61 := u5x3 h.g4.c541 (neg2 b71) b1 b5 b68
  have b50 : v 50 := u4x1 h.g15.c3034 b29 b57 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3043 b29 b57 b64
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b7 : v 7 := u5x1 h.g46.c8172 (neg2 b50) b75 b42 b49
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  exact u4x4 h.g17.c3283 (neg2 b83) b34 b55 b69

theorem d10445 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 85 ∨ v 78 ∨ ¬ v 35 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b84 : v 84 := u11x0 (d10444 v h) (neg2 b6) b85 b78 (neg2 b35) b42 b41 b49 b29 b5 b70
  have b40 : v 40 := u5x3 (d10337 v h) b41 b49 (neg2 b84) b42
  have b63 : ¬ v 63 := u4x3 h.g26.c4470 (neg2 b84) b49 b55
  have b62 : v 62 := u4x3 h.g26.c4467 (neg2 b84) b49 b55
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b34 : v 34 := u8x1 (d10268 v h) (neg2 b62) (neg2 b84) b49 b41 b29 b42 b5
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b57 : ¬ v 57 := u5x3 h.g7.c877 (neg2 b84) b7 b55 b69
  have b50 : ¬ v 50 := u5x0 h.g46.c8169 b7 b75 (neg2 b84) b49
  have b64 : ¬ v 64 := u5x0 h.g40.c7386 b5 b77 (neg2 b82) b47
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d10446 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ ¬ v 35 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b6 : ¬ v 6 := u12x0 (d10445 v h) b85 b78 (neg2 b35) b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b84 : v 84 := u5x3 h.g31.c5068 (neg2 b68) b29 (neg2 b71) b91
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d10447 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b77 : ¬ v 77 := u4x2 h.g49.c8532 (neg2 b63) b49 b42
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b40 : v 40 := u4x2 h.g21.c3789 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b64 : v 64 := u4x3 h.g15.c3043 b29 (neg2 b54) b57
  have b84 : ¬ v 84 := u4x0 h.g26.c4470 b49 b55 (neg2 b63)
  exact u5x5 h.g40.c7383 (neg2 b64) b5 b77 b84 b47

theorem d10448 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 34 ∨ ¬ v 78 ∨ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : ¬ v 54 := u4x1 h.g15.c3050 b29 b34 (neg2 b68)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b55 : v 55 := u5x2 h.g16.c3149 (neg2 b78) b29 b34 (neg2 b68)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b63 : v 63 := u5x3 h.g22.c3988 (neg2 b91) b42 (neg2 b55) b70
  exact u5x5 h.g49.c8522 (neg2 b63) b49 b76 b42 (neg2 b91)

theorem d10449 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 78 ∨ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b68 : ¬ v 68 := u8x0 (d10448 v h) b34 (neg2 b78) b42 b41 b49 b29 b70
  have b61 : v 61 := u5x3 h.g4.c541 (neg2 b71) b1 b5 b68
  have b90 : v 90 := u5x4 h.g29.c4882 (neg2 b61) b29 (neg2 b71) (neg2 b78)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b69 : ¬ v 69 := u5x0 h.g45.c8021 b41 b34 b84 (neg2 b90)
  exact u5x5 h.g16.c3145 (neg2 b78) b29 b55 (neg2 b61) b69

theorem d10450 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 6 ∨ v 84 ∨ ¬ v 78 ∨ ¬ v 35 ∨ v 42 ∨ v 41 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u10x0 (d10449 v h) (neg2 b71) b84 (neg2 b78) b42 b41 b49 b29 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b55 : ¬ v 55 := u5x2 h.g21.c3777 (neg2 b76) b41 (neg2 b62) b42
  have b90 : v 90 := u5x4 h.g29.c4882 (neg2 b61) b29 (neg2 b71) (neg2 b78)
  have b69 : v 69 := u5x4 h.g16.c3145 (neg2 b78) b29 b55 (neg2 b61)
  exact u4x4 h.g45.c8009 (neg2 b69) b41 b77 (neg2 b90)

theorem d10451 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 34 ∨ v 84 ∨ ¬ v 78 ∨ v 42 ∨ v 41 ∨ v 49 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b69 : v 69 := u5x4 h.g16.c3148 (neg2 b78) b29 b55 b34
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  exact u5x5 h.g45.c8020 (neg2 b69) b41 b34 b84 b91

theorem d10452 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 84 ∨ ¬ v 35 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : ¬ v 85 := u9x0 (d10447 v h) b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b78 : v 78 := u11x1 (d10446 v h) b85 (neg2 b35) b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b71 : ¬ v 71 := u11x0 (d10450 v h) (neg2 b6) b84 (neg2 b78) (neg2 b35) b42 b41 b49 b29 b5 b70
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b75 : v 75 := u8x0 (d10451 v h) b34 b84 (neg2 b78) b42 b41 b49 b29
  have b64 : ¬ v 64 := u5x0 h.g40.c7392 b5 (neg2 b75) b84 b47
  have b63 : ¬ v 63 := u4x2 h.g24.c4245 (neg2 b75) b47 b49
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  exact u5x5 h.g27.c4594 (neg2 b50) b1 b29 (neg2 b78) b89

theorem d10453 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 78 ∨ v 85 ∨ v 41 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  exact u5x5 (d10419 v h) (neg2 b78) (neg2 b68) b90 b89 b29

theorem d10454 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 35 ∨ v 70 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u11x1 (d10446 v h) b85 (neg2 b35) b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b6 : v 6 := u7x0 (d10453 v h) (neg2 b78) b85 b41 b29 b5 b70
  have b84 : v 84 := u11x1 (d10452 v h) (neg2 b6) (neg2 b35) b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  have b40 : v 40 := u5x3 (d10337 v h) b41 b49 (neg2 b84) b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  exact u4x4 h.g28.c4702 (neg2 b54) b29 (neg2 b78) b89

theorem d10455 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 70 ∨ v 5 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : v 43 := u7x0 (d10400 v h) b49 (neg2 b48) b70 b5 (neg2 b36) b29
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d10442 v h) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b35 : v 35 := u7x0 (d10443 v h) b49 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b85 : ¬ v 85 := u9x0 (d10447 v h) b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5 b70
  exact u10x10 (d10454 v h) b85 (neg2 b35) b70 b42 b41 (neg2 b43) b49 (neg2 b36) b29 b5

theorem d10456 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 35 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : v 7 := u4x0 h.g46.c8074 b35 b78 b85
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b62 : v 62 := u5x3 h.g17.c3305 (neg2 b84) b35 b55 (neg2 b68)
  have b40 : v 40 := u4x1 h.g40.c7333 (neg2 b62) b76 b90
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c394 (neg2 b39) (neg2 b33) (neg2 b40)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d10457 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 33 ∨ v 57 ∨ ¬ v 85 ∨ v 43 ∨ v 29 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x1 h.g23.c4015 b43 b57 b64
  have b47 : v 47 := u4x1 h.g23.c4024 b43 b57 b64
  have b34 : v 34 := u5x3 h.g17.c3337 (neg2 b85) b29 b56 b70
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d10458 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b85 : v 85 := u9x0 (d10456 v h) b35 b43 (neg2 b42) (neg2 b49) b29 b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b82 : v 82 := u5x3 h.g27.c4593 (neg2 b50) b1 b29 b43
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b64 : v 64 := u8x0 (d10457 v h) (neg2 b33) b57 (neg2 b85) b43 b29 b70 (neg2 b48)
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  have b77 : v 77 := u5x2 h.g40.c7384 (neg2 b64) b5 (neg2 b82) b91
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b55 : v 55 := u4x2 h.g17.c3309 (neg2 b84) b35 (neg2 b61)
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  exact u4x4 h.g22.c3967 (neg2 b90) b41 (neg2 b55) b70

theorem d10459 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 7 ∨ v 85 ∨ v 57 ∨ ¬ v 35 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  exact u5x5 h.g40.c7389 (neg2 b64) b5 b77 b40 b47

theorem d10460 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 34 ∨ v 43 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u5x0 h.g30.c4974 b1 b29 (neg2 b78) b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4596 b1 b29 (neg2 b78) b43
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d10461 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ v 57 ∨ ¬ v 35 ∨ v 43 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : v 7 := u9x1 (d10459 v h) b78 b85 b57 (neg2 b35) b43 (neg2 b42) (neg2 b49) b5
  exact u4x4 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7) (neg2 b49)

theorem d10462 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b35 : v 35 := u8x0 (d10458 v h) b43 (neg2 b42) (neg2 b49) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b57 : ¬ v 57 := u7x0 (d10383 v h) b34 b41 b43 b29 b5 b70
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b85 : v 85 := u9x0 (d10461 v h) b78 b57 (neg2 b35) b43 (neg2 b42) (neg2 b49) b5 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b69 : v 69 := u5x4 h.g26.c4423 (neg2 b82) b47 (neg2 b56) (neg2 b63)
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  exact u4x4 h.g21.c3770 (neg2 b76) b41 b54 (neg2 b69)

theorem d10463 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 35 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u6x0 (d10462 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b68 : v 68 := u5x4 h.g4.c541 (neg2 b71) b1 b5 b61
  have b64 : ¬ v 64 := u5x4 h.g4.c542 (neg2 b71) b1 b5 b61
  have b43 : v 43 := u4x3 h.g31.c5079 (neg2 b68) b29 b84
  have b91 : v 91 := u5x4 h.g31.c5068 (neg2 b68) b29 (neg2 b71) b84
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1744 b15 b50 b20 b64

theorem d10464 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u6x0 (d10462 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b85 : v 85 := u7x0 (d10463 v h) b35 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b78 : ¬ v 78 := u5x3 h.g27.c4595 (neg2 b50) b1 b29 (neg2 b85)
  have b82 : v 82 := u5x3 h.g27.c4592 (neg2 b50) b1 b29 (neg2 b85)
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b62 : v 62 := u5x3 h.g6.c831 (neg2 b82) b5 (neg2 b50) b7
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b40 : v 40 := u4x1 h.g22.c3948 (neg2 b89) (neg2 b62) b42
  have b56 : v 56 := u5x2 h.g17.c3336 (neg2 b85) b29 (neg2 b61) b35
  have b64 : ¬ v 64 := u5x0 h.g40.c7385 b5 b77 (neg2 b82) (neg2 b89)
  have b43 : v 43 := u4x0 h.g23.c4015 (neg2 b56) b57 b64
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  exact u4x4 h.g40.c7359 (neg2 b63) b47 b76 (neg2 b82)

theorem d10465 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 47 ∨ v 75 ∨ v 7 ∨ v 41 ∨ ¬ v 43 ∨ v 34 ∨ v 42 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b89 : v 89 := u5x4 h.g46.c8170 (neg2 b50) b7 b75 b42
  have b91 : ¬ v 91 := u5x4 h.g46.c8171 (neg2 b50) b7 b75 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b82 : ¬ v 82 := u5x3 h.g40.c7358 (neg2 b63) b47 b76 (neg2 b89)
  have b83 : v 83 := u5x3 h.g40.c7355 (neg2 b63) b47 b76 (neg2 b89)
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b3 : v 3 := u5x1 h.g33.c5871 (neg2 b50) b75 b82 b45
  have b4 : v 4 := u5x1 h.g35.c6519 (neg2 b50) b75 b82 b46
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d10466 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 62 ∨ ¬ v 84 ∨ v 75 ∨ v 57 ∨ v 7 ∨ v 41 ∨ ¬ v 43 ∨ v 34 ∨ v 42 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b50 : ¬ v 50 := u5x0 h.g46.c8170 b7 b75 b42 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b90 : v 90 := u5x4 h.g48.c8491 (neg2 b62) b42 b76 (neg2 b84)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d10467 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 63 ∨ v 47 ∨ ¬ v 61 ∨ ¬ v 71 ∨ v 41 ∨ v 34 ∨ v 42 ∨ v 29 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  exact u4x4 h.g21.c3771 (neg2 b76) b41 b54 b42

theorem d10468 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 43 ∨ v 85 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b35 : v 35 := u6x0 (d10464 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b42 : ¬ v 42 := u6x0 (d10462 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u12x0 (d10465 v h) b47 b75 b7 b41 (neg2 b43) b34 b42 (neg2 b36) b29 b5 b70
  have b84 : v 84 := u5x3 h.g40.c7383 (neg2 b64) b5 b77 b47
  have b82 : ¬ v 82 := u5x3 h.g40.c7386 (neg2 b64) b5 b77 b47
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b89 : v 89 := u12x0 (d10466 v h) (neg2 b62) (neg2 b84) b75 b57 b7 b41 (neg2 b43) b34 b42 (neg2 b49) (neg2 b48)
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b83 : v 83 := u10x0 (d10467 v h) (neg2 b63) b47 (neg2 b61) (neg2 b71) b41 b34 b42 b29 b70
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g3.c414 (neg2 b45) (neg2 b35) (neg2 b49)
  exact u4x4 h.g34.c6190 (neg2 b61) b31 b38 b90

theorem d10469 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 85 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b35 : v 35 := u6x0 (d10464 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u6x0 (d10462 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b78 : v 78 := u8x0 (d10468 v h) (neg2 b43) b85 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  have b69 : ¬ v 69 := u4x0 h.g45.c8027 b41 b34 (neg2 b90)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  exact u5x5 h.g16.c3148 (neg2 b78) b29 b55 b34 b69

theorem d10470 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 36 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b35 : v 35 := u6x0 (d10464 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u6x0 (d10462 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b43 : ¬ v 43 := u7x0 (d10469 v h) b85 (neg2 b36) b29 b5 b70 (neg2 b48)
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b84 : v 84 := u5x3 h.g30.c4962 (neg2 b64) b1 (neg2 b71) b43
  have b82 : ¬ v 82 := u5x3 h.g40.c7386 (neg2 b64) b5 b77 b47
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4593 b1 b29 b82 b43
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b41 : v 41 := u4x1 h.g21.c3771 (neg2 b76) b54 b42
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d10471 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ v 7 ∨ v 54 ∨ ¬ v 63 ∨ v 57 ∨ ¬ v 85 ∨ v 34 ∨ v 42 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b82 : ¬ v 82 := u4x3 h.g40.c7359 (neg2 b63) b47 b76
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  have b50 : ¬ v 50 := u5x0 h.g27.c4592 b1 b29 b82 (neg2 b85)
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  exact u4x4 h.g7.c894 (neg2 b84) b7 b5 b62

theorem d10472 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 29 ∨ ¬ v 48 ∨ v 70 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u6x0 (d10455 v h) (neg2 b36) (neg2 b48) b70 b5 b29
  have b42 : ¬ v 42 := u6x0 (d10462 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b35 : v 35 := u6x0 (d10464 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b85 : v 85 := u6x0 (d10470 v h) (neg2 b36) b29 b5 b70 (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b6 : v 6 := u5x3 h.g7.c925 (neg2 b85) b1 b5 b70
  have b63 : v 63 := u5x3 h.g7.c919 (neg2 b85) b1 b5 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b41 : v 41 := u11x0 (d10471 v h) b47 b7 b54 (neg2 b63) b57 (neg2 b85) b34 b42 b29 b5
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b64 : v 64 := u8x0 (d10457 v h) (neg2 b33) b57 (neg2 b85) b43 b29 b70 (neg2 b48)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b77 : v 77 := u5x2 h.g40.c7386 (neg2 b64) b5 (neg2 b82) b47
  exact u4x4 h.g21.c3795 (neg2 b77) b42 b54 (neg2 b62)

theorem d10473 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 71 ∨ v 41 ∨ v 35 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b68 : v 68 := u5x4 h.g20.c3634 (neg2 b71) b36 b54 b41
  have b69 : ¬ v 69 := u5x4 h.g20.c3635 (neg2 b71) b36 b54 b41
  have b91 : v 91 := u4x3 h.g31.c5083 (neg2 b68) b29 b36
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d10474 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 78 ∨ v 85 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d10475 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 71 ∨ v 41 ∨ v 35 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  exact u5x5 h.g4.c542 (neg2 b71) b1 b5 b61 (neg2 b64)

theorem d10476 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 41 ∨ v 35 ∨ v 85 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b34 : v 34 := u9x0 (d10473 v h) (neg2 b71) b41 b35 b49 b36 b29 b5 b70
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b50 : v 50 := u7x0 (d10475 v h) (neg2 b71) b41 b35 b36 b29 b5
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b6 : v 6 := u4x2 h.g8.c1033 (neg2 b89) b5 b70
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b45 : ¬ v 45 := u6x0 (d10474 v h) (neg2 b6) (neg2 b34) b78 b85 (neg2 b48)
  exact u4x4 h.g23.c4083 b45 b47 (neg2 b63) b49

theorem d10477 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 78 ∨ v 41 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  exact u5x5 h.g6.c731 (neg2 b78) b1 b5 b62 (neg2 b64)

theorem d10478 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 35 ∨ v 85 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b78 : v 78 := u9x0 (d10476 v h) b41 b35 b85 b49 b29 b5 b70 (neg2 b48)
  have b55 : ¬ v 55 := u7x0 (d10477 v h) (neg2 b78) b41 b36 b29 b5 b70
  have b61 : ¬ v 61 := u5x3 h.g16.c3147 (neg2 b78) b29 b55 b35
  have b34 : v 34 := u5x3 h.g16.c3150 (neg2 b78) b29 b55 b35
  have b62 : v 62 := u5x3 h.g16.c3144 (neg2 b78) b29 b55 b35
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b77 : ¬ v 77 := u4x0 h.g25.c4287 b49 (neg2 b56) b61
  have b33 : v 33 := u4x1 h.g38.c7105 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b69 : ¬ v 69 := u5x0 h.g45.c8003 b41 b77 b84 (neg2 b90)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b50 : v 50 := u7x0 (d10475 v h) (neg2 b71) b41 b35 b36 b29 b5
  have b63 : ¬ v 63 := u5x3 h.g26.c4414 (neg2 b82) b47 b55 b69
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  exact u4x4 h.g8.c1027 (neg2 b89) b5 b63 b70

theorem d10479 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 41 ∨ v 35 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g27.c4579 b1 b75 b36 b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4786 b1 b29 b36 b90
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d10480 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 35 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b55 : v 55 := u5x2 h.g16.c3150 (neg2 b78) b29 b34 b35
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b6 : v 6 := u4x2 h.g8.c1033 (neg2 b89) b5 b70
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b77 : ¬ v 77 := u4x0 h.g25.c4281 b49 b54 (neg2 b63)
  have b64 : v 64 := u4x3 h.g19.c3529 b36 (neg2 b55) b57
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  exact u5x5 h.g40.c7385 (neg2 b64) b5 b77 (neg2 b82) (neg2 b89)

theorem d10481 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 34 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 35 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u4x4 h.g22.c3946 (neg2 b89) b40 (neg2 b62) b70

theorem d10482 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 41 ∨ v 70 ∨ v 35 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u10x0 (d10480 v h) (neg2 b78) (neg2 b41) b35 (neg2 b42) b49 b36 b29 b5 b70
  have b7 : v 7 := u9x0 (d10481 v h) (neg2 b34) (neg2 b78) (neg2 b41) b35 b36 b29 b5 b70
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4786 b1 b29 b36 b90
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d10483 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 35 ∨ v 70 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u10x0 (d10479 v h) (neg2 b41) b35 b85 (neg2 b42) b49 b36 b29 b5 b70
  exact u9x9 (d10482 v h) (neg2 b78) (neg2 b41) b70 b35 (neg2 b42) b49 b36 b29 b5

theorem d10484 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b41 : v 41 := u8x0 (d10478 v h) b35 b85 b49 b29 b5 b70 (neg2 b48)
  exact u9x9 (d10483 v h) (neg2 b41) b35 b70 b85 (neg2 b42) b49 b36 b29 b5

theorem d10485 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 41 ∨ ¬ v 35 ∨ v 85 ∨ ¬ v 42 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b50 : ¬ v 50 := u5x0 h.g27.c4597 b1 b29 b36 b89
  have b57 : v 57 := u4x2 h.g15.c3035 b29 b50 (neg2 b68)
  exact u5x5 h.g5.c545 (neg2 b71) b1 b5 (neg2 b57) (neg2 b64)

theorem d10486 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 78 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u7x0 (d10477 v h) (neg2 b78) b41 b36 b29 b5 b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b69 : v 69 := u5x4 h.g16.c3148 (neg2 b78) b29 b55 b34
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b40 : v 40 := u4x1 h.g19.c3545 b36 b41 (neg2 b69)
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  exact u4x4 h.g15.c3058 b29 b33 b34 b64

theorem d10487 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 35 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u9x0 (d10485 v h) b41 (neg2 b35) b85 (neg2 b42) b36 b29 b5 b70
  have b6 : v 6 := u7x0 (d10453 v h) (neg2 b78) b85 b41 b29 b5 b70
  have b55 : ¬ v 55 := u7x0 (d10477 v h) (neg2 b78) b41 b36 b29 b5 b70
  have b34 : v 34 := u9x0 (d10486 v h) (neg2 b78) b41 (neg2 b35) (neg2 b42) b36 b29 b5 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b84 : ¬ v 84 := u9x1 (d10403 v h) b7 (neg2 b35) (neg2 b42) b41 b49 b29 b5 b70
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b40 : v 40 := u4x2 h.g22.c3976 (neg2 b90) b41 b70
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b89 : ¬ v 89 := u5x4 h.g40.c7400 (neg2 b64) b5 b33 b84
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  have b77 : ¬ v 77 := u5x2 h.g47.c8335 (neg2 b56) b49 b82 b89
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  exact u5x5 h.g16.c3145 (neg2 b78) b29 b55 (neg2 b61) b69

theorem d10488 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 35 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : v 41 := u9x0 (d10487 v h) (neg2 b35) b85 (neg2 b42) b49 b36 b29 b5 b70
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b57 : ¬ v 57 := u5x3 h.g5.c546 (neg2 b71) b1 b5 b7
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b91 : v 91 := u5x4 h.g30.c4975 (neg2 b64) b1 b29 b36
  have b89 : ¬ v 89 := u5x4 h.g40.c7388 (neg2 b64) b5 b77 b40
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b82 : v 82 := u5x3 h.g47.c8327 (neg2 b56) b49 b75 (neg2 b91)
  have b50 : ¬ v 50 := u5x0 h.g27.c4597 b1 b29 b36 b89
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  exact u5x5 h.g20.c3649 (neg2 b71) b36 b40 (neg2 b62) b68

theorem d10489 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 35 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u9x0 (d10487 v h) (neg2 b35) b85 (neg2 b42) b49 b36 b29 b5 b70
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b68 : v 68 := u5x4 h.g20.c3649 (neg2 b71) b36 b40 (neg2 b62)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b84 : ¬ v 84 := u5x3 h.g47.c8329 (neg2 b56) b49 b75 b89
  exact u4x4 h.g45.c7994 (neg2 b68) b34 b84 (neg2 b90)

theorem d10490 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 85 ∨ v 70 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : v 41 := u9x0 (d10487 v h) (neg2 b35) b85 (neg2 b42) b49 b36 b29 b5 b70
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b78 : v 78 := u9x0 (d10488 v h) (neg2 b35) b85 (neg2 b42) b49 b36 b29 b5 b70
  have b62 : ¬ v 62 := u9x0 (d10489 v h) (neg2 b35) b85 (neg2 b42) b49 b36 b29 b5 b70
  have b7 : v 7 := u5x4 h.g6.c732 (neg2 b78) b1 b5 b62
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  exact u5x5 h.g27.c4597 (neg2 b50) b1 b29 b36 b89

theorem d10491 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 29 ∨ v 5 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : ¬ v 36 := u5x0 (d10472 v h) b29 (neg2 b48) b70 b5
  have b35 : v 35 := u8x0 (d10484 v h) b85 (neg2 b42) b49 b29 b5 b70 (neg2 b48)
  exact u8x8 (d10490 v h) (neg2 b35) b85 b70 (neg2 b42) b49 b36 b29 b5

theorem d10492 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x3 h.g7.c922 (neg2 b85) b1 b5 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4976 b1 b29 b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4598 b1 b29 b36 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d10493 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 42 ∨ v 49 ∨ v 85 ∨ v 36 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d10494 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 42 ∨ v 49 ∨ v 36 ∨ v 29 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b77 : ¬ v 77 := u4x2 h.g49.c8532 (neg2 b63) b49 b42
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4470 b49 b55 (neg2 b63)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b64 : ¬ v 64 := u5x0 h.g40.c7382 b5 b77 b84 (neg2 b89)
  exact u4x4 h.g15.c3043 b29 (neg2 b54) b57 b64

end Cached8101.SevenCore
