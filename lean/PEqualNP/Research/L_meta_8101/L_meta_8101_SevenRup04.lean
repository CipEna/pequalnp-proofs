import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup03

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d9957 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 40 ∨ ¬ v 36 ∨ ¬ v 54 ∨ ¬ v 74 ∨ v 71 ∨ v 22 ∨ ¬ v 53 ∨ v 81 ∨ v 33 ∨ ¬ v 29 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u4x3 h.g39.c7184 b26 b33 b81
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g35.c6452 b4 (neg2 b74) (neg2 b88)
  have b69 : v 69 := u5x4 h.g13.c2674 (neg2 b78) b22 b26 b62
  have b67 : ¬ v 67 := u5x4 h.g13.c2666 (neg2 b78) b22 (neg2 b53) b62
  have b75 : v 75 := u5x2 h.g28.c4657 (neg2 b53) b22 (neg2 b78) b89
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b61 : v 61 := u4x2 h.g21.c3755 (neg2 b75) b40 (neg2 b69)
  exact u4x4 h.g16.c3127 b32 (neg2 b54) (neg2 b61) b67

theorem d9958 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b81 : ¬ v 81 := u6x0 (d9951 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b29 : v 29 := u6x0 (d9944 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b71 : ¬ v 71 := u4x1 h.g27.c4557 b22 b81 b43
  have b74 : v 74 := u4x1 h.g27.c4548 b22 b81 b43
  have b54 : v 54 := u5x2 h.g5.c612 (neg2 b74) b4 b6 b7
  have b36 : v 36 := u11x0 (d9956 v h) b22 b7 b81 b33 (neg2 b47) b62 b43 b6 b70 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b26 : v 26 := u13x0 (d9957 v h) b40 (neg2 b36) (neg2 b54) (neg2 b74) b71 b22 (neg2 b53) b81 b33 (neg2 b29) b62 b4
  have b28 : v 28 := u8x0 (d9955 v h) (neg2 b26) b71 b22 (neg2 b53) (neg2 b47) b62 b6
  have b49 : ¬ v 49 := u4x3 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28)
  have b42 : v 42 := u4x2 h.g45.c8064 b7 b71 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d9959 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 89 ∨ ¬ v 22 ∨ ¬ v 53 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u4x1 h.g47.c8296 (neg2 b54) b42 b89
  have b28 : v 28 := u5x1 h.g47.c8260 (neg2 b53) (neg2 b77) b42 b89
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d9960 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 56 ∨ ¬ v 88 ∨ v 89 ∨ ¬ v 22 ∨ v 7 ∨ v 33 ∨ ¬ v 29 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b71 : ¬ v 71 := u4x2 h.g28.c4752 (neg2 b56) b43 b36
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b69 : v 69 := u5x4 h.g25.c4312 (neg2 b78) b43 (neg2 b56) b62
  have b49 : v 49 := u5x4 h.g25.c4314 (neg2 b78) b43 (neg2 b56) b62
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b57 : v 57 := u4x2 h.g19.c3521 b36 b50 (neg2 b69)
  have b41 : v 41 := u4x2 h.g19.c3527 b36 b50 (neg2 b69)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b42 : v 42 := u7x0 (d9959 v h) (neg2 b54) (neg2 b77) b89 (neg2 b22) (neg2 b53) (neg2 b29)
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  exact u5x5 h.g48.c8363 (neg2 b57) b7 (neg2 b77) b83 (neg2 b91)

theorem d9961 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 36 ∨ v 89 ∨ ¬ v 22 ∨ ¬ v 53 ∨ v 33 ∨ ¬ v 29 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  exact u5x5 h.g47.c8263 (neg2 b53) b28 b35 b82 b89

theorem d9962 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b81 : ¬ v 81 := u6x0 (d9951 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b29 : v 29 := u6x0 (d9944 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b22 : v 22 := u7x0 (d9958 v h) b7 (neg2 b5) b62 b6 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d9635 v h) b26 (neg2 b22) b33 (neg2 b29) b70
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b36 : v 36 := u13x0 (d9960 v h) (neg2 b56) (neg2 b88) b89 (neg2 b22) b7 b33 (neg2 b29) (neg2 b47) b62 b43 b6 b4
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b42 : ¬ v 42 := u8x0 (d9961 v h) (neg2 b36) b89 (neg2 b22) (neg2 b53) b33 (neg2 b29) b62
  have b82 : ¬ v 82 := u9x2 (d9931 v h) b33 b42 b7 b40 b62 b43 b6 b70
  have b75 : v 75 := u4x2 h.g28.c4737 (neg2 b56) b43 b82
  have b71 : ¬ v 71 := u4x2 h.g28.c4746 (neg2 b56) b43 b82
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b32 : v 32 := u5x1 h.g18.c3433 (neg2 b88) b33 (neg2 b61) b70
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d9963 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u6x0 (d9944 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b81 : ¬ v 81 := u6x0 (d9951 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b7 : v 7 := u6x0 (d9962 v h) (neg2 b5) b62 b6 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  exact u5x5 h.g7.c988 (neg2 b88) b4 b56 b6 b70

theorem d9964 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 22 ∨ v 42 ∨ v 29 ∨ v 90 ∨ ¬ v 67 ∨ v 62 ∨ v 43 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b82 : ¬ v 82 := u4x0 h.g14.c2783 b26 b62 (neg2 b67)
  have b60 : ¬ v 60 := u4x2 h.g12.c2408 b22 b26 (neg2 b67)
  have b27 : v 27 := u4x2 h.g12.c2411 b22 b26 (neg2 b67)
  have b25 : v 25 := u5x1 h.g13.c2756 (neg2 b81) b26 b62 (neg2 b67)
  have b57 : v 57 := u4x2 h.g12.c2405 b22 b26 (neg2 b67)
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b53 : ¬ v 53 := u5x0 h.g28.c4674 b22 b29 b82 b43
  have b39 : v 39 := u4x0 h.g20.c3603 b53 b60 b42
  have b41 : ¬ v 41 := u4x3 h.g3.c353 (neg2 b25) (neg2 b39) (neg2 b27)
  have b76 : v 76 := u5x2 h.g36.c6709 (neg2 b57) b4 (neg2 b81) b90
  exact u4x4 h.g21.c3771 (neg2 b76) b41 b54 b42

theorem d9965 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 22 ∨ v 29 ∨ v 5 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b83 : v 83 := u5x3 h.g39.c7210 (neg2 b57) b5 b33 b90
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b76 : v 76 := u5x2 h.g36.c6709 (neg2 b57) b4 (neg2 b81) b90
  have b50 : v 50 := u4x1 h.g23.c4009 b43 (neg2 b63) b64
  exact u5x5 h.g43.c7690 (neg2 b50) b6 (neg2 b76) (neg2 b83) b89

theorem d9966 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 26 ∨ v 42 ∨ v 88 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  exact u4x4 h.g46.c8161 b28 b35 b42 b88

theorem d9967 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 42 ∨ v 29 ∨ v 5 ∨ ¬ v 47 ∨ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b84 : v 84 := u5x3 h.g30.c5052 (neg2 b67) b22 b29 b43
  have b26 : v 26 := u9x0 (d9964 v h) b22 b42 b29 b90 (neg2 b67) b62 b43 b4
  have b33 : v 33 := u8x0 (d9965 v h) b22 b29 b5 b43 b6 b70 b4
  have b49 : ¬ v 49 := u6x0 (d9966 v h) (neg2 b33) (neg2 b26) b42 b88 (neg2 b47)
  have b46 : v 46 := u8x1 (d9876 v h) (neg2 b81) b42 b89 (neg2 b67) b62 b49 b4
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b50 : ¬ v 50 := u5x0 h.g35.c6538 b4 b32 (neg2 b81) b89
  have b57 : ¬ v 57 := u5x0 h.g36.c6727 b4 b32 (neg2 b81) b90
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d9968 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u5x0 (d9963 v h) b62 b6 b70 (neg2 b1)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b7 : v 7 := u4x3 h.g4.c522 b4 b5 b6
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u5x2 (d9742 v h) b29 b43 b70 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b22 : v 22 := u10x0 (d9967 v h) b42 b29 b5 (neg2 b47) b62 b43 b6 b70 b4
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b74 : v 74 := u4x1 h.g46.c8143 b28 b42 b88
  have b77 : ¬ v 77 := u4x1 h.g46.c8152 b28 b42 b88
  have b68 : v 68 := u5x4 h.g5.c628 (neg2 b74) b4 b5 b6
  have b78 : ¬ v 78 := u5x3 h.g31.c5064 (neg2 b68) b29 b77 b43
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b85 : v 85 := u4x3 h.g34.c6445 b4 (neg2 b74) b78
  have b26 : v 26 := u4x2 h.g14.c2838 (neg2 b84) b28 b62
  have b55 : v 55 := u4x2 h.g14.c2820 (neg2 b84) b28 b62
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b26)
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b57 : ¬ v 57 := u5x0 h.g39.c7207 b5 (neg2 b75) b40 b90
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b56 : ¬ v 56 := u4x1 h.g23.c4015 b43 b57 b64
  exact u5x5 h.g17.c3334 (neg2 b85) b29 b56 (neg2 b61) b70

theorem d9969 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 74 ∨ v 22 ∨ v 89 ∨ v 64 ∨ ¬ v 67 ∨ v 62 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x0 h.g14.c2783 b26 b62 (neg2 b67)
  have b78 : ¬ v 78 := u5x0 h.g13.c2675 b22 b26 b62 (neg2 b67)
  have b50 : ¬ v 50 := u5x0 h.g35.c6526 b4 (neg2 b74) b82 b89
  have b85 : v 85 := u4x3 h.g34.c6445 b4 (neg2 b74) b78
  have b63 : ¬ v 63 := u4x2 h.g23.c4009 b43 b50 b64
  exact u5x5 h.g14.c2863 (neg2 b85) b22 b26 b63 b70

theorem d9970 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 74 ∨ v 36 ∨ v 90 ∨ v 89 ∨ v 5 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b50 : ¬ v 50 := u5x0 h.g35.c6529 b4 (neg2 b74) (neg2 b81) b89
  have b57 : ¬ v 57 := u5x0 h.g36.c6718 b4 (neg2 b74) (neg2 b81) b90
  exact u4x4 h.g19.c3521 b36 b50 b57 (neg2 b69)

theorem d9972 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 28 ∨ v 81 ∨ ¬ v 26 ∨ v 36 ∨ v 90 ∨ v 64 ∨ v 88 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u4x1 h.g3.c356 (neg2 b26) (neg2 b28) (neg2 b42)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b76 : v 76 := u5x2 h.g39.c7198 (neg2 b57) b5 b40 b90
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  exact u4x4 h.g43.c7660 b27 (neg2 b76) b81 b88

theorem d9973 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 22 ∨ v 35 ∨ v 90 ∨ v 89 ∨ v 64 ∨ ¬ v 67 ∨ v 88 ∨ v 5 ∨ v 62 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b77 : v 77 := u5x2 h.g30.c5040 (neg2 b67) b22 b36 b43
  have b26 : v 26 := u10x0 (d9969 v h) (neg2 b74) b22 b89 b64 (neg2 b67) b62 b43 b70 b4
  have b81 : ¬ v 81 := u8x0 (d9970 v h) (neg2 b74) b36 b90 b89 b5 b62 b4
  have b28 : v 28 := u4x0 h.g46.c8155 b35 b81 b88
  have b42 : ¬ v 42 := u9x0 (d9972 v h) (neg2 b28) b81 (neg2 b26) b36 b90 b64 b88 b5
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d9974 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 35 ∨ v 90 ∨ v 89 ∨ v 64 ∨ ¬ v 7 ∨ ¬ v 67 ∨ v 88 ∨ v 5 ∨ v 62 ∨ v 43 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b36 : v 36 := u13x0 (d9973 v h) b22 b35 b90 b89 b64 (neg2 b67) b88 b5 b62 b43 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  exact u5x5 h.g30.c5034 (neg2 b67) b22 b77 b84 b43

theorem d9975 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 46 ∨ ¬ v 77 ∨ v 74 ∨ ¬ v 69 ∨ v 28 ∨ v 35 ∨ v 89 ∨ ¬ v 67 ∨ v 88 ∨ ¬ v 47 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b82 : ¬ v 82 := u4x0 h.g14.c2783 b26 b62 (neg2 b67)
  have b40 : v 40 := u4x2 h.g39.c7171 b26 b74 b88
  have b60 : ¬ v 60 := u5x3 h.g13.c2651 (neg2 b77) b28 b26 (neg2 b67)
  have b53 : ¬ v 53 := u5x0 h.g47.c8263 b28 b35 b82 b89
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  exact u4x4 h.g20.c3602 b39 b53 b60 (neg2 b69)

theorem d9976 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b47 : v 47 := u5x0 (d9925 v h) b62 b6 b70 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d9963 v h) b62 b6 b70 (neg2 b1)
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b7 : v 7 := u4x3 h.g4.c522 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b29 : v 29 := u5x0 (d9968 v h) b62 b6 b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b22 : v 22 := u13x0 (d9974 v h) b35 b90 b89 b64 (neg2 b7) (neg2 b67) b88 b5 b62 b43 b70 (neg2 b1)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b42 : v 42 := u4x2 h.g46.c8161 b28 b35 b88
  have b84 : ¬ v 84 := u4x2 h.g46.c8158 b28 b35 b88
  have b81 : v 81 := u4x2 h.g46.c8155 b28 b35 b88
  have b36 : ¬ v 36 := u4x1 h.g0.c90 (neg2 b1) (neg2 b7) (neg2 b42)
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b74 : ¬ v 74 := u8x1 (d9970 v h) (neg2 b81) b36 b90 b89 b5 b62 b4
  have b71 : ¬ v 71 := u5x2 h.g31.c5097 (neg2 b69) b36 b84 b43
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b46 : v 46 := u4x3 h.g34.c6441 b4 b71 (neg2 b81)
  have b26 : v 26 := u12x0 (d9975 v h) (neg2 b46) (neg2 b77) b74 (neg2 b69) b28 b35 b89 (neg2 b67) b88 (neg2 b47) b62
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26)
  have b25 : ¬ v 25 := u4x0 h.g3.c373 (neg2 b46) (neg2 b26) (neg2 b47)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b55 : v 55 := u5x2 h.g13.c2739 (neg2 b81) b25 b62 b28
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b27 : v 27 := u4x3 h.g13.c2637 (neg2 b77) b28 b54
  have b40 : v 40 := u5x3 h.g39.c7207 (neg2 b57) b5 (neg2 b75) b90
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d9977 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 69 ∨ v 71 ∨ v 36 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u5x2 h.g6.c799 (neg2 b81) b4 b6 b69
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  exact u5x5 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62) b70

theorem d9978 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 7 ∨ v 71 ∨ v 36 ∨ ¬ v 62 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b85 : v 85 := u4x3 h.g45.c8059 b7 b71 (neg2 b84)
  exact u5x5 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62) b70

theorem d9979 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 33 ∨ v 36 ∨ v 22 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b81 : ¬ v 81 := u8x0 (d9977 v h) b69 b71 b36 (neg2 b62) b6 b70 b4
  have b84 : ¬ v 84 := u7x0 (d9978 v h) b7 b71 b36 (neg2 b62) b6 b70
  have b88 : ¬ v 88 := u5x4 h.g37.c6905 (neg2 b64) b4 (neg2 b74) b84
  have b91 : v 91 := u5x4 h.g37.c6904 (neg2 b64) b4 (neg2 b74) b84
  have b90 : ¬ v 90 := u5x4 h.g44.c7877 (neg2 b64) b6 (neg2 b76) b84
  have b27 : v 27 := u4x0 h.g43.c7660 (neg2 b76) b81 b88
  have b26 : v 26 := u4x0 h.g39.c7183 b33 b81 b88
  have b56 : v 56 := u4x2 h.g8.c1071 (neg2 b91) b7 b6
  have b78 : v 78 := u4x2 h.g45.c8057 b7 b71 (neg2 b91)
  have b40 : v 40 := u4x1 h.g40.c7351 (neg2 b62) b33 b90
  have b41 : ¬ v 41 := u4x3 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27)
  have b63 : ¬ v 63 := u5x3 h.g25.c4315 (neg2 b78) b43 (neg2 b56) b69
  have b85 : v 85 := u4x3 h.g42.c7585 b6 (neg2 b76) b41
  exact u5x5 h.g14.c2854 (neg2 b85) b22 (neg2 b53) b63 b70

theorem d9980 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 35 ∨ ¬ v 7 ∨ v 71 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b69 : v 69 := u8x1 (d9977 v h) (neg2 b81) b71 b36 (neg2 b62) b6 b70 b4
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  exact u4x4 h.g49.c8512 (neg2 b62) b42 b35 b90

theorem d9981 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 81 ∨ v 35 ∨ ¬ v 7 ∨ v 33 ∨ ¬ v 74 ∨ v 36 ∨ ¬ v 5 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b47 : v 47 := u4x3 h.g39.c7185 b26 b33 b81
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g8.c997 (neg2 b88) b4 b6 b70
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  exact u5x5 h.g37.c6905 (neg2 b64) b4 (neg2 b74) b84 (neg2 b88)

theorem d9982 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 22 ∨ ¬ v 5 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u4x0 (d9976 v h) b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b7 : v 7 := u9x0 (d9979 v h) b33 b36 b22 (neg2 b62) b43 b6 b70 b4
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b81 : ¬ v 81 := u10x0 (d9980 v h) b35 (neg2 b7) b71 b36 (neg2 b5) (neg2 b62) b6 b70 b4
  have b26 : v 26 := u12x0 (d9981 v h) b81 b35 (neg2 b7) b33 (neg2 b74) b36 (neg2 b5) (neg2 b62) b6 b70 b4
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b88 : v 88 := u4x3 h.g46.c8155 b28 b35 b81
  have b49 : v 49 := u4x3 h.g46.c8157 b28 b35 b81
  have b50 : ¬ v 50 := u5x2 h.g8.c997 (neg2 b88) b4 b6 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b42 : v 42 := u4x3 h.g19.c3525 b36 b50 (neg2 b62)
  exact u7x7 (d9887 v h) (neg2 b5) (neg2 b42) (neg2 b29) b47 (neg2 b62) (neg2 b7) (neg2 b1)

theorem d9983 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 26 ∨ v 78 ∨ v 29 ∨ ¬ v 81 ∨ v 40 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b34 : v 34 := u6x0 (d9574 v h) b70 b78 b33 b29 b6
  have b88 : v 88 := u4x3 h.g39.c7189 b26 b33 b40
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  have b39 : v 39 := u5x1 h.g22.c3919 (neg2 b88) b40 (neg2 b62) b70
  have b32 : v 32 := u4x1 h.g35.c6458 b4 (neg2 b81) (neg2 b88)
  exact u4x4 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34) (neg2 b41)

theorem d9984 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 33 ∨ v 26 ∨ v 78 ∨ ¬ v 81 ∨ v 40 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b32 : v 32 := u4x1 h.g35.c6458 b4 (neg2 b81) (neg2 b88)
  have b74 : ¬ v 74 := u4x1 h.g34.c6449 b4 (neg2 b81) (neg2 b88)
  have b47 : v 47 := u4x3 h.g39.c7173 b26 b74 b40
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b75 : v 75 := u5x2 h.g36.c6682 (neg2 b56) b46 (neg2 b81) b89
  have b69 : ¬ v 69 := u4x3 h.g21.c3758 (neg2 b75) b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7342 (neg2 b62) b40 (neg2 b75)
  have b48 : v 48 := u5x3 h.g26.c4399 (neg2 b81) b46 (neg2 b56) b69
  have b34 : v 34 := u4x1 h.g42.c7589 b6 b78 (neg2 b90)
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9985 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 82 ∨ v 78 ∨ v 29 ∨ ¬ v 81 ∨ v 7 ∨ v 40 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b33 : v 33 := u10x0 (d9983 v h) b26 b78 b29 (neg2 b81) b40 (neg2 b62) b6 b70 b4
  have b88 : ¬ v 88 := u10x0 (d9984 v h) (neg2 b33) b26 b78 (neg2 b81) b40 (neg2 b62) b6 b70 b4
  have b75 : ¬ v 75 := u4x1 h.g39.c7180 b26 b40 b88
  have b74 : v 74 := u4x1 h.g39.c7168 b26 (neg2 b82) b88
  have b39 : v 39 := u5x1 h.g36.c6655 (neg2 b55) b75 (neg2 b81) b89
  have b41 : v 41 := u4x1 h.g44.c7819 (neg2 b55) b75 b89
  have b42 : v 42 := u4x1 h.g47.c8305 (neg2 b55) b75 b89
  have b54 : v 54 := u5x2 h.g5.c612 (neg2 b74) b4 b6 b7
  have b32 : v 32 := u5x1 h.g35.c6637 (neg2 b54) (neg2 b74) (neg2 b81) b89
  have b34 : ¬ v 34 := u4x2 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b41)
  have b35 : ¬ v 35 := u4x2 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b42)
  exact u4x4 h.g15.c3051 b29 (neg2 b54) b34 b35

theorem d9986 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 26 ∨ v 29 ∨ v 50 ∨ ¬ v 53 ∨ v 7 ∨ v 40 ∨ v 22 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b47 : v 47 := u4x3 h.g40.c7353 (neg2 b62) b40 b33
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b27 : v 27 := u4x1 h.g15.c2995 (neg2 b90) (neg2 b53) b70
  have b71 : v 71 := u4x1 h.g42.c7571 b6 b78 (neg2 b90)
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27)
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b68 : v 68 := u5x4 h.g24.c4129 (neg2 b71) b43 (neg2 b56) b48
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b61 : ¬ v 61 := u4x2 h.g15.c3038 b29 b50 (neg2 b68)
  exact u5x5 h.g12.c2478 (neg2 b71) b22 (neg2 b53) b61 b28

theorem d9988 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 33 ∨ ¬ v 26 ∨ ¬ v 81 ∨ ¬ v 53 ∨ v 7 ∨ v 89 ∨ v 40 ∨ ¬ v 62 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b25 : v 25 := u5x1 h.g35.c6601 (neg2 b53) b75 (neg2 b81) b89
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b32 : ¬ v 32 := u4x1 h.g2.c331 (neg2 b25) (neg2 b26) (neg2 b33)
  exact u5x5 h.g35.c6628 (neg2 b54) b32 b75 (neg2 b81) b89

theorem d9989 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 47 ∨ ¬ v 33 ∨ v 78 ∨ v 29 ∨ v 7 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b48 : v 48 := u4x3 h.g42.c7581 b6 (neg2 b76) b78
  have b34 : v 34 := u5x3 h.g17.c3346 (neg2 b85) b29 (neg2 b54) b70
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d9990 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 81 ∨ v 7 ∨ v 40 ∨ v 22 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b78 : ¬ v 78 := u4x2 h.g27.c4569 b22 b29 b43
  have b82 : v 82 := u5x3 h.g28.c4674 (neg2 b53) b22 b29 b43
  have b26 : v 26 := u11x0 (d9985 v h) (neg2 b82) b78 b29 (neg2 b81) b7 b40 (neg2 b62) b6 b70 b4
  have b33 : v 33 := u12x0 (d9986 v h) (neg2 b26) b29 b50 (neg2 b53) b7 b40 b22 (neg2 b62) b43 b6 b70
  have b47 : v 47 := u10x0 (d9988 v h) (neg2 b33) (neg2 b26) (neg2 b81) (neg2 b53) b7 b89 b40 (neg2 b62) b6
  have b76 : ¬ v 76 := u8x0 (d9989 v h) (neg2 b47) (neg2 b33) b78 b29 b7 b6 b70
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b27 : v 27 := u4x1 h.g15.c2995 (neg2 b90) (neg2 b53) b70
  have b34 : v 34 := u4x1 h.g42.c7589 b6 b78 (neg2 b90)
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27) (neg2 b34)

theorem d9991 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 5 ∨ ¬ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  have b34 : v 34 := u4x1 h.g18.c3490 (neg2 b90) b33 b70
  exact u4x4 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34) (neg2 b41)

theorem d9992 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 5 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u4x0 (d9976 v h) b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b36 : v 36 := u6x0 (d9982 v h) b22 (neg2 b5) b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b29 : ¬ v 29 := u6x0 (d9991 v h) (neg2 b36) (neg2 b5) (neg2 b62) b70 (neg2 b1)
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b7 : v 7 := u10x2 (d9990 v h) b29 (neg2 b81) b40 b22 (neg2 b62) b43 b6 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b77 : ¬ v 77 := u4x0 h.g21.c3813 b42 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4000 b42 b40 (neg2 b62) b70
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  exact u5x5 h.g6.c799 (neg2 b81) b4 b55 b6 b69

theorem d9993 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 89 ∨ v 33 ∨ ¬ v 76 ∨ v 71 ∨ v 36 ∨ v 26 ∨ ¬ v 62 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : ¬ v 88 := u4x3 h.g34.c6440 b4 b71 (neg2 b81)
  have b69 : v 69 := u8x1 (d9977 v h) (neg2 b81) b71 b36 (neg2 b62) b6 b70 b4
  have b82 : ¬ v 82 := u4x2 h.g39.c7186 b26 b33 b88
  have b50 : v 50 := u4x1 h.g19.c3524 b36 (neg2 b62) (neg2 b69)
  exact u5x5 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b82 b89

theorem d9994 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 5 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : v 22 := u5x0 (d9992 v h) (neg2 b5) b6 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b62 : v 62 := u4x0 (d9976 v h) b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b89 : ¬ v 89 := u6x0 (d9635 v h) b26 (neg2 b22) b33 (neg2 b29) b70
  have b81 : ¬ v 81 := u11x0 (d9993 v h) b89 b33 (neg2 b76) b71 b36 b26 (neg2 b62) b6 b70 b4
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g8.c997 (neg2 b88) b4 b6 b70
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b63 : ¬ v 63 := u5x3 h.g25.c4315 (neg2 b78) b43 (neg2 b56) b69
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b25 : v 25 := u5x1 h.g14.c2944 (neg2 b88) b26 b63 b70
  have b32 : v 32 := u5x1 h.g18.c3421 (neg2 b88) (neg2 b54) b63 b70
  exact u4x4 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b25) (neg2 b32)

theorem d9995 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 7 ∨ ¬ v 81 ∨ v 29 ∨ v 40 ∨ v 26 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u10x2 (d9983 v h) b33 b26 b29 (neg2 b81) b40 (neg2 b62) b6 b70 b4
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b56 : ¬ v 56 := u4x0 h.g29.c4758 b43 b29 (neg2 b78)
  exact u4x4 h.g8.c1044 (neg2 b90) b6 b56 b7

theorem d9996 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 33 ∨ ¬ v 81 ∨ v 29 ∨ v 40 ∨ v 26 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : v 56 := u5x2 h.g7.c988 (neg2 b88) b4 b6 b70
  have b78 : v 78 := u10x3 (d9984 v h) (neg2 b88) (neg2 b33) b26 (neg2 b81) b40 (neg2 b62) b6 b70 b4
  exact u4x4 h.g29.c4758 (neg2 b56) b43 b29 (neg2 b78)

theorem d9997 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 81 ∨ v 29 ∨ v 40 ∨ ¬ v 36 ∨ v 26 ∨ ¬ v 22 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b55 : v 55 := u5x2 h.g6.c801 (neg2 b81) b4 b6 b7
  have b33 : v 33 := u11x0 (d9995 v h) b7 (neg2 b81) b29 b40 b26 (neg2 b62) b43 b6 b70 b4
  have b88 : ¬ v 88 := u11x0 (d9996 v h) (neg2 b33) (neg2 b81) b29 b40 b26 (neg2 b62) b43 b6 b70 b4
  have b75 : ¬ v 75 := u4x1 h.g39.c7180 b26 b40 b88
  have b39 : v 39 := u5x1 h.g36.c6655 (neg2 b55) b75 (neg2 b81) b89
  have b25 : v 25 := u5x1 h.g35.c6601 (neg2 b53) b75 (neg2 b81) b89
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d9998 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 5 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u4x0 (d9976 v h) b6 b70 (neg2 b1)
  have b36 : v 36 := u5x0 (d9994 v h) (neg2 b5) b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b29 : ¬ v 29 := u6x0 (d9991 v h) (neg2 b36) (neg2 b5) (neg2 b62) b70 (neg2 b1)
  have b22 : v 22 := u5x0 (d9992 v h) (neg2 b5) b6 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u12x0 (d9997 v h) (neg2 b81) b29 b40 (neg2 b36) b26 (neg2 b22) (neg2 b62) b43 b6 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b77 : ¬ v 77 := u4x0 h.g21.c3813 b42 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4000 b42 b40 (neg2 b62) b70
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  exact u5x5 h.g6.c799 (neg2 b81) b4 b55 b6 b69

theorem d9999 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 53 ∨ v 40 ∨ ¬ v 36 ∨ ¬ v 22 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u4x1 h.g15.c2995 (neg2 b90) (neg2 b53) b70
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d10000 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 81 ∨ v 29 ∨ v 40 ∨ ¬ v 36 ∨ v 26 ∨ ¬ v 22 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b82 : v 82 := u9x0 (d9937 v h) b26 b81 b7 b29 b43 b6 b70 b4
  have b90 : ¬ v 90 := u6x0 (d9999 v h) (neg2 b53) b40 (neg2 b36) (neg2 b22) b70
  have b33 : v 33 := u4x2 h.g40.c7351 (neg2 b62) b40 b90
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b78 : ¬ v 78 := u4x2 h.g28.c4704 (neg2 b54) b29 b43
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b47 : ¬ v 47 := u8x1 (d9989 v h) (neg2 b76) (neg2 b33) b78 b29 b7 b6 b70
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  have b61 : ¬ v 61 := u5x3 h.g17.c3343 (neg2 b85) b29 (neg2 b54) b70
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b69 : v 69 := u4x3 h.g26.c4432 (neg2 b82) b47 (neg2 b63)
  have b41 : v 41 := u5x1 h.g21.c3782 (neg2 b76) b40 b61 (neg2 b69)
  have b88 : ¬ v 88 := u4x3 h.g34.c6446 b4 (neg2 b74) b78
  have b27 : v 27 := u4x0 h.g43.c7663 (neg2 b76) (neg2 b83) b88
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d10001 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u4x0 (d9976 v h) b6 b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b22 : v 22 := u5x0 (d9992 v h) (neg2 b5) b6 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b36 : v 36 := u5x0 (d9994 v h) (neg2 b5) b6 b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b29 : ¬ v 29 := u6x0 (d9991 v h) (neg2 b36) (neg2 b5) (neg2 b62) b70 (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b81 : ¬ v 81 := u5x0 (d9998 v h) (neg2 b5) b6 b70 (neg2 b1)
  have b7 : v 7 := u12x0 (d10000 v h) b81 b29 b40 (neg2 b36) b26 (neg2 b22) (neg2 b62) b43 b6 b70 b4
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b77 : ¬ v 77 := u4x0 h.g21.c3813 b42 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4000 b42 b40 (neg2 b62) b70
  have b53 : ¬ v 53 := u5x0 h.g47.c8251 b28 b75 b42 b89
  have b67 : ¬ v 67 := u5x0 h.g41.c7468 b26 b77 b40 b91
  exact u4x4 h.g4.c502 b4 b53 b6 b67

theorem d10002 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 90 ∨ v 89 ∨ v 5 ∨ ¬ v 62 ∨ v 43 ∨ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b7 : v 7 := u4x3 h.g4.c522 b4 b5 b6
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b40 : v 40 := u4x1 h.g19.c3541 b36 (neg2 b62) b64
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b83 : ¬ v 83 := u5x3 h.g43.c7690 (neg2 b50) b6 (neg2 b76) b89
  have b82 : v 82 := u5x3 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b89
  have b42 : v 42 := u4x1 h.g49.c8512 (neg2 b62) b35 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b56 : v 56 := u5x2 h.g21.c3821 (neg2 b85) b36 (neg2 b62) (neg2 b69)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  exact u4x4 h.g25.c4287 (neg2 b77) b49 (neg2 b56) b61

theorem d10003 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 29 ∨ ¬ v 76 ∨ v 89 ∨ v 64 ∨ v 43 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b50 : v 50 := u4x1 h.g23.c4009 b43 (neg2 b63) b64
  exact u5x5 h.g43.c7690 (neg2 b50) b6 (neg2 b76) (neg2 b83) b89

theorem d10004 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 63 ∨ ¬ v 85 ∨ v 29 ∨ ¬ v 35 ∨ v 42 ∨ v 5 ∨ v 43 ∨ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b88 : ¬ v 88 := u5x0 h.g8.c1006 b4 b5 b6 b70
  have b81 : v 81 := u4x2 h.g27.c4565 b22 b29 (neg2 b85)
  have b33 : v 33 := u8x0 (d9965 v h) b22 b29 b5 b43 b6 b70 b4
  have b26 : v 26 := u5x2 h.g14.c2863 (neg2 b85) b22 b63 b70
  have b56 : v 56 := u5x2 h.g14.c2845 (neg2 b85) b22 b63 b70
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b57 : v 57 := u4x2 h.g23.c4015 b43 (neg2 b56) b64
  have b74 : v 74 := u4x1 h.g46.c8143 b28 b42 b88
  exact u5x5 h.g36.c6718 (neg2 b57) b4 (neg2 b74) (neg2 b81) b90

theorem d10005 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d9890 v h) b6 b70 (neg2 b1)
  have b62 : v 62 := u4x0 (d9976 v h) b6 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10001 v h) b6 b70 (neg2 b1)
  have b67 : v 67 := u4x3 h.g4.c520 b4 b5 b6
  have b7 : v 7 := u4x3 h.g4.c522 b4 b5 b6
  have b64 : ¬ v 64 := u4x3 h.g4.c521 b4 b5 b6
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b36 : v 36 := u8x0 (d10002 v h) b90 b89 b5 (neg2 b62) b43 b6 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b29 : ¬ v 29 := u4x1 h.g0.c69 (neg2 b1) (neg2 b7) (neg2 b35)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b78 : ¬ v 78 := u4x2 h.g31.c5082 (neg2 b68) b29 b43
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b63 : ¬ v 63 := u7x0 (d10003 v h) b29 (neg2 b76) b89 b64 b43 b6
  have b54 : ¬ v 54 := u5x2 h.g17.c3340 (neg2 b85) b29 b63 b70
  have b27 : v 27 := u4x1 h.g13.c2609 (neg2 b76) b54 (neg2 b67)
  have b22 : v 22 := u11x0 (d10004 v h) b63 (neg2 b85) b29 (neg2 b35) b42 b5 b43 b6 b70 b4
  have b41 : v 41 := u4x1 h.g21.c3771 (neg2 b76) b54 b42
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d10006 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 55 ∨ v 50 ∨ v 74 ∨ ¬ v 71 ∨ ¬ v 81 ∨ v 29 ∨ v 36 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : v 40 := u4x2 h.g39.c7173 b26 b74 b47
  have b82 : ¬ v 82 := u4x2 h.g39.c7170 b26 b74 b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b68 : v 68 := u5x4 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b76 : ¬ v 76 := u5x2 h.g44.c7824 (neg2 b55) b41 b82 b48
  have b57 : v 57 := u4x2 h.g15.c3035 b29 b50 (neg2 b68)
  exact u5x5 h.g36.c6709 (neg2 b57) b4 b76 (neg2 b81) b90

theorem d10007 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 7 ∨ v 29 ∨ v 22 ∨ v 36 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u4x3 h.g27.c4571 b22 b29 b36
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6449 b4 (neg2 b81) (neg2 b88)
  have b50 : ¬ v 50 := u5x2 h.g6.c804 (neg2 b81) b4 b62 b7
  have b55 : v 55 := u5x2 h.g6.c795 (neg2 b81) b4 b62 b7
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b26 : v 26 := u14x0 (d10006 v h) (neg2 b55) b50 b74 (neg2 b71) (neg2 b81) b29 b36 b47 b48 (neg2 b5) (neg2 b6) b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b67 : ¬ v 67 := u4x3 h.g12.c2393 b22 b50 b27
  have b41 : v 41 := u4x2 h.g43.c7659 b27 b74 b48
  have b64 : v 64 := u4x3 h.g12.c2392 b22 b50 b27
  have b46 : v 46 := u4x0 h.g24.c4111 b47 b48 b67
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b77 : v 77 := u5x2 h.g37.c6899 (neg2 b64) b4 (neg2 b81) (neg2 b88)
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b49 : v 49 := u4x1 h.g25.c4299 (neg2 b77) b47 (neg2 b63)
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  exact u5x5 h.g36.c6656 (neg2 b55) b39 b75 (neg2 b81) (neg2 b88)

theorem d10008 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 81 ∨ v 7 ∨ v 85 ∨ ¬ v 88 ∨ v 22 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : v 33 := u4x1 h.g39.c7185 b26 b81 b47
  have b74 : v 74 := u4x1 h.g39.c7167 b26 b81 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b69 : v 69 := u5x4 h.g13.c2674 (neg2 b78) b22 b26 b62
  have b28 : v 28 := u5x4 h.g13.c2676 (neg2 b78) b22 b26 b62
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b42 : ¬ v 42 := u4x3 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  exact u4x4 h.g41.c7524 (neg2 b69) b40 b77 b47

theorem d10009 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 29 ∨ v 22 ∨ v 36 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u4x3 h.g27.c4571 b22 b29 b36
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b81 : ¬ v 81 := u12x0 (d10007 v h) b7 b29 b22 b36 b47 b48 (neg2 b5) b62 (neg2 b6) b70 b4
  have b26 : v 26 := u12x0 (d10008 v h) b81 b7 b85 (neg2 b88) b22 b47 b48 (neg2 b5) b62 (neg2 b6) b4
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b74 : v 74 := u4x1 h.g42.c7653 b27 b81 b48
  have b34 : v 34 := u4x1 h.g43.c7671 b27 b81 b48
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b39 : v 39 := u4x2 h.g35.c6452 b4 (neg2 b74) (neg2 b88)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  have b68 : ¬ v 68 := u5x4 h.g16.c3161 (neg2 b78) b29 b33 b62
  have b40 : v 40 := u4x1 h.g41.c7542 (neg2 b69) b33 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b25 : ¬ v 25 := u4x0 h.g3.c352 (neg2 b39) (neg2 b26) (neg2 b40)
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  exact u5x5 h.g14.c2932 (neg2 b88) b25 b56 b27 b70

theorem d10010 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 22 ∨ v 36 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b7 : v 7 := u11x0 (d10009 v h) b29 b22 b36 b47 b48 (neg2 b5) b62 (neg2 b6) b70 b4
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b83 : ¬ v 83 := u5x0 h.g26.c4458 b48 b47 b62 b49
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  exact u5x5 h.g7.c982 (neg2 b88) b4 b56 b63 b70

theorem d10011 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 7 ∨ v 33 ∨ v 34 ∨ v 36 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b55 : v 55 := u5x2 h.g6.c795 (neg2 b81) b4 b62 b7
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u6x6 (d9910 v h) b40 (neg2 b85) b33 b36 b47 b70

theorem d10012 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 33 ∨ v 34 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d10013 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 36 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b81 : v 81 := u7x0 (d10012 v h) b33 b34 b47 b48 (neg2 b5) (neg2 b6)
  have b7 : v 7 := u12x1 (d10011 v h) (neg2 b81) b33 b34 b36 b47 b48 (neg2 b5) b62 (neg2 b6) b70 b4
  have b32 : v 32 := u6x1 (d9542 v h) (neg2 b29) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g24.c4113 b46 b47 b48 b49

theorem d10014 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 54 ∨ v 55 ∨ v 61 ∨ v 26 ∨ v 47 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u5x0 h.g6.c795 b4 b55 b62 b7
  have b74 : ¬ v 74 := u5x0 h.g5.c606 b4 b54 b61 b7
  exact u4x4 h.g39.c7167 b26 b74 b81 b47

theorem d10015 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : ¬ v 29 := u7x0 (d10013 v h) b36 (neg2 b43) (neg2 b5) b62 b70 (neg2 b1)
  have b22 : v 22 := u8x1 (d10010 v h) b29 b36 (neg2 b43) (neg2 b5) b62 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g15.c3004 b27 b26 b70
  have b89 : ¬ v 89 := u4x0 h.g14.c2977 b26 b27 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : v 7 := u8x0 (d10014 v h) b54 b55 b61 b26 b47 b62 b4
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b46 : v 46 := u4x0 h.g24.c4113 b47 b48 b49
  have b25 : v 25 := u4x3 (d9538 v h) b27 b28 b26
  exact u4x4 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b25) (neg2 b46)

theorem d10016 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 40 ∨ v 41 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b34 : v 34 := u4x2 h.g44.c7839 (neg2 b55) b41 b48
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  exact u4x4 h.g41.c7515 (neg2 b68) b33 b40 b47

theorem d10017 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 29 ∨ v 22 ∨ v 40 ∨ v 41 ∨ ¬ v 36 ∨ v 47 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b55 : ¬ v 55 := u7x0 (d10016 v h) b40 b41 b47 b48 (neg2 b5) (neg2 b6)
  have b81 : ¬ v 81 := u5x0 h.g6.c795 b4 b55 b62 b7
  have b88 : v 88 := u4x3 h.g27.c4564 b22 b29 b81
  have b85 : ¬ v 85 := u4x3 h.g27.c4565 b22 b29 b81
  have b39 : v 39 := u5x1 h.g22.c3922 (neg2 b88) b40 b41 b70
  have b26 : v 26 := u12x0 (d10008 v h) b81 b7 b85 (neg2 b88) b22 b47 b48 (neg2 b5) b62 (neg2 b6) b4
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b78 : ¬ v 78 := u5x0 h.g13.c2663 b22 b55 b27 (neg2 b67)
  exact u4x4 h.g34.c6446 b4 (neg2 b74) b78 (neg2 b88)

theorem d10018 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b39 : v 39 := u6x1 (d9545 v h) (neg2 b36) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  exact u4x4 h.g24.c4113 b46 b47 b48 b49

theorem d10019 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 81 ∨ v 47 ∨ v 48 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  exact u7x7 (d10012 v h) b81 b33 b34 b47 b48 (neg2 b5) (neg2 b6)

theorem d10020 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b36 : v 36 := u6x0 (d10015 v h) (neg2 b43) (neg2 b5) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b55 : ¬ v 55 := u7x0 (d10016 v h) b40 b41 b47 b48 (neg2 b5) (neg2 b6)
  have b7 : ¬ v 7 := u6x0 (d10018 v h) (neg2 b36) (neg2 b43) (neg2 b5) (neg2 b6) (neg2 b1)
  have b81 : ¬ v 81 := u5x0 h.g6.c795 b4 b55 b62 b7
  have b29 : ¬ v 29 := u7x0 (d10019 v h) b81 b47 b48 (neg2 b5) (neg2 b6) (neg2 b1)
  have b22 : v 22 := u14x2 (d10017 v h) b7 b29 b40 b41 (neg2 b36) b47 b48 (neg2 b43) (neg2 b5) b62 (neg2 b6) b70 b4
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b33 : v 33 := u4x1 h.g39.c7191 b26 b40 b47
  have b34 : v 34 := u4x1 h.g43.c7677 b27 b41 b48
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d10021 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 74 ∨ v 7 ∨ v 89 ∨ v 90 ∨ v 36 ∨ v 43 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : v 55 := u5x2 h.g6.c795 (neg2 b81) b4 b62 b7
  have b50 : ¬ v 50 := u5x2 h.g6.c804 (neg2 b81) b4 b62 b7
  have b46 : v 46 := u4x3 h.g35.c6450 b4 (neg2 b74) (neg2 b81)
  have b57 : ¬ v 57 := u5x0 h.g36.c6718 b4 (neg2 b74) (neg2 b81) b90
  have b39 : v 39 := u4x1 h.g36.c6667 (neg2 b55) (neg2 b74) b89
  have b42 : v 42 := u4x3 h.g19.c3531 b36 (neg2 b55) b57
  have b49 : v 49 := u4x3 h.g22.c4008 b43 b50 b57
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d10022 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 22 ∨ v 7 ∨ v 36 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u5x0 (d10020 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b81 : ¬ v 81 := u9x0 (d10021 v h) (neg2 b74) b7 b89 b90 b36 b43 b62 b4
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b48 : v 48 := u7x3 (d10019 v h) (neg2 b29) b81 b47 (neg2 b5) (neg2 b6) (neg2 b1)
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b88 : v 88 := u4x3 h.g43.c7669 b27 b34 b81
  have b32 : v 32 := u5x1 h.g18.c3436 (neg2 b88) b33 b34 b70
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b85 : ¬ v 85 := u4x3 (d9514 v h) (neg2 b32) b36 (neg2 b88)
  have b69 : v 69 := u5x4 h.g25.c4321 (neg2 b78) b43 b47 b62
  have b49 : v 49 := u5x4 h.g25.c4323 (neg2 b78) b43 b47 b62
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b40 : v 40 := u4x1 h.g41.c7542 (neg2 b69) b33 b47
  have b64 : ¬ v 64 := u5x0 h.g37.c6905 b4 (neg2 b74) b84 (neg2 b88)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  exact u5x5 h.g13.c2658 (neg2 b78) b22 b55 b62 b28

theorem d10023 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 36 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u5x0 (d10020 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b81 : ¬ v 81 := u9x0 (d10021 v h) (neg2 b74) b7 b89 b90 b36 b43 b62 b4
  have b47 : v 47 := u8x0 (d10022 v h) b22 b7 b36 (neg2 b5) b62 b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  have b32 : v 32 := u5x1 h.g18.c3436 (neg2 b88) b33 b34 b70
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b85 : ¬ v 85 := u4x3 (d9514 v h) (neg2 b32) b36 (neg2 b88)
  have b69 : v 69 := u5x4 h.g13.c2674 (neg2 b78) b22 b26 b62
  have b28 : v 28 := u5x4 h.g13.c2676 (neg2 b78) b22 b26 b62
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d10024 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 26 ∨ v 7 ∨ v 89 ∨ v 34 ∨ v 36 ∨ v 43 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b55 : v 55 := u5x2 h.g6.c795 (neg2 b81) b4 b62 b7
  have b71 : ¬ v 71 := u4x2 h.g28.c4725 (neg2 b55) b36 b43
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b41 : v 41 := u4x1 h.g44.c7837 (neg2 b55) b34 b89
  have b88 : ¬ v 88 := u4x3 h.g34.c6440 b4 b71 (neg2 b81)
  have b40 : v 40 := u4x2 h.g39.c7180 b26 (neg2 b75) b88
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d10025 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u5x0 (d10020 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b22 : v 22 := u7x0 (d10023 v h) b7 b36 (neg2 b5) b62 b70 (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b81 : ¬ v 81 := u11x0 (d10024 v h) b26 b7 b89 b34 b36 b43 (neg2 b5) b62 (neg2 b6) b4
  have b47 : v 47 := u4x3 h.g39.c7185 b26 b33 b81
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d10026 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u5x0 (d10020 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b7 : v 7 := u6x0 (d10025 v h) b36 (neg2 b5) b62 b70 (neg2 b1)
  have b32 : v 32 := u6x1 (d9542 v h) (neg2 b29) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b91 : ¬ v 91 := u5x0 h.g19.c3517 b35 b33 b34 b70
  have b83 : ¬ v 83 := u5x0 h.g17.c3297 b34 b33 b62 b35
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b74 : ¬ v 74 := u5x0 h.g5.c604 b4 b54 b61 b68
  have b22 : v 22 := u4x0 h.g27.c4554 b74 b36 b43
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b25 : ¬ v 25 := u4x2 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b32)
  exact u4x4 (d9538 v h) b27 b28 b26 b25

theorem d10027 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 22 ∨ v 7 ∨ v 89 ∨ v 90 ∨ v 40 ∨ v 41 ∨ v 43 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b55 : v 55 := u5x2 h.g6.c795 (neg2 b81) b4 b62 b7
  have b50 : ¬ v 50 := u5x2 h.g6.c804 (neg2 b81) b4 b62 b7
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  have b76 : ¬ v 76 := u4x2 h.g44.c7828 (neg2 b55) b41 b89
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b57 : ¬ v 57 := u5x0 h.g36.c6709 b4 b76 (neg2 b81) b90
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d10028 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 89 ∨ v 90 ∨ v 40 ∨ v 41 ∨ v 43 ∨ ¬ v 5 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u10x0 (d10027 v h) b22 b7 b89 b90 b40 b41 b43 b62 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b81 : ¬ v 81 := u5x0 h.g6.c795 b4 b55 b62 b7
  have b74 : ¬ v 74 := u5x0 h.g5.c606 b4 b54 b61 b7
  exact u4x4 h.g27.c4548 b22 b74 b81 b43

theorem d10029 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 29 ∨ v 7 ∨ v 89 ∨ v 90 ∨ v 40 ∨ v 41 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b55 : v 55 := u5x2 h.g6.c795 (neg2 b81) b4 b62 b7
  have b50 : ¬ v 50 := u5x2 h.g6.c804 (neg2 b81) b4 b62 b7
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  have b76 : ¬ v 76 := u4x2 h.g44.c7828 (neg2 b55) b41 b89
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b57 : ¬ v 57 := u5x0 h.g36.c6709 b4 b76 (neg2 b81) b90
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d10030 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 27 ∨ v 26 ∨ ¬ v 22 ∨ v 40 ∨ v 41 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u5x1 h.g22.c3922 (neg2 b88) b40 b41 b70
  have b25 : v 25 := u5x1 h.g14.c2950 (neg2 b88) b26 b27 b70
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d10031 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 88 ∨ v 27 ∨ v 26 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u4x1 h.g43.c7669 b27 b81 b88
  have b33 : v 33 := u4x1 h.g39.c7183 b26 b81 b88
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d10032 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u5x0 (d10026 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b43 : ¬ v 43 := u5x0 (d10020 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b22 : v 22 := u11x0 (d10028 v h) b7 b89 b90 b40 b41 b43 (neg2 b5) b62 (neg2 b6) (neg2 b1)
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b88 : ¬ v 88 := u8x0 (d10030 v h) b27 b26 (neg2 b22) b40 b41 (neg2 b36) b70
  have b81 : v 81 := u6x0 (d10031 v h) b88 b27 b26 (neg2 b5) (neg2 b6)
  have b34 : v 34 := u4x1 h.g43.c7675 b27 b41 b88
  have b29 : v 29 := u9x1 (d10029 v h) (neg2 b81) b7 b89 b90 b40 b41 b62 b4
  exact u4x4 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6) (neg2 b34)

theorem d10033 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : v 39 := u6x1 (d9545 v h) (neg2 b36) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  have b32 : v 32 := u6x1 (d9542 v h) (neg2 b29) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b1)
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d10034 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u5x0 (d10020 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b36 : v 36 := u5x0 (d10026 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b7 : v 7 := u5x0 (d10032 v h) (neg2 b5) b62 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b81 : ¬ v 81 := u5x0 h.g6.c793 b4 b55 b62 b69
  have b29 : ¬ v 29 := u6x0 (d10033 v h) (neg2 b7) (neg2 b36) (neg2 b5) (neg2 b6) (neg2 b1)
  have b22 : v 22 := u4x0 h.g27.c4566 b29 b81 b43
  have b26 : ¬ v 26 := u4x3 h.g0.c46 (neg2 b1) (neg2 b22) (neg2 b5)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b88 : ¬ v 88 := u8x0 (d10030 v h) b27 b26 (neg2 b22) b40 b41 (neg2 b36) b70
  exact u6x6 (d10031 v h) b81 b88 b27 b26 (neg2 b5) (neg2 b6)

theorem d10035 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 88 ∨ v 29 ∨ v 22 ∨ v 82 ∨ v 84 ∨ v 7 ∨ v 5 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b89 : ¬ v 89 := u4x0 h.g14.c2974 b26 (neg2 b60) b70
  have b64 : v 64 := u4x3 h.g12.c2407 b22 b26 (neg2 b60)
  have b28 : v 28 := u4x3 h.g12.c2409 b22 b26 (neg2 b60)
  have b25 : v 25 := u5x1 h.g14.c2947 (neg2 b88) b26 (neg2 b60) b70
  have b77 : v 77 := u5x2 h.g37.c6896 (neg2 b64) b4 b84 (neg2 b88)
  have b32 : v 32 := u5x2 h.g37.c6914 (neg2 b64) b4 b84 (neg2 b88)
  have b35 : ¬ v 35 := u4x3 h.g3.c333 (neg2 b25) (neg2 b32) (neg2 b28)
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b50 : ¬ v 50 := u5x0 h.g46.c8173 b7 (neg2 b77) b82 b89
  exact u4x4 h.g15.c3039 b29 b50 (neg2 b61) b35

theorem d10036 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 40 ∨ ¬ v 26 ∨ ¬ v 90 ∨ ¬ v 88 ∨ v 29 ∨ v 48 ∨ v 81 ∨ v 84 ∨ v 57 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b34 : v 34 := u4x1 h.g43.c7670 b27 b81 (neg2 b90)
  have b74 : v 74 := u4x1 h.g42.c7653 b27 b81 b48
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b64 : ¬ v 64 := u5x0 h.g37.c6905 b4 (neg2 b74) b84 (neg2 b88)
  exact u4x4 h.g15.c3052 b29 b33 b57 b64

theorem d10037 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 41 ∨ v 29 ∨ v 48 ∨ v 82 ∨ v 57 ∨ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b50 : v 50 := u4x1 h.g19.c3521 b36 b57 (neg2 b69)
  exact u5x5 h.g47.c8174 (neg2 b50) b7 (neg2 b77) b82 (neg2 b91)

theorem d10038 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 90 ∨ v 85 ∨ v 29 ∨ v 48 ∨ v 57 ∨ v 7 ∨ v 36 ∨ v 5 ∨ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b75 : v 75 := u5x2 h.g44.c7841 (neg2 b56) b48 b82 (neg2 b90)
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b69 : ¬ v 69 := u8x0 (d10037 v h) b41 b29 b48 b82 b57 b7 b36
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  exact u5x5 h.g16.c3142 (neg2 b78) b29 b55 b62 b69

theorem d10039 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 22 ∨ v 48 ∨ v 7 ∨ v 36 ∨ v 5 ∨ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b85 : ¬ v 85 := u4x3 h.g27.c4571 b22 b29 b36
  have b90 : v 90 := u5x4 h.g29.c4867 (neg2 b60) b22 b29 b36
  have b26 : v 26 := u10x0 (d10035 v h) (neg2 b88) b29 b22 b82 b84 b7 b5 b70 b4
  have b41 : v 41 := u11x0 (d10038 v h) (neg2 b90) b85 b29 b48 b57 b7 b36 b5 b62 b70
  have b40 : ¬ v 40 := u11x1 (d10036 v h) (neg2 b41) (neg2 b26) (neg2 b90) (neg2 b88) b29 b48 b81 b84 b57 b4
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b32 : v 32 := u5x2 h.g37.c6914 (neg2 b64) b4 b84 (neg2 b88)
  have b25 : ¬ v 25 := u4x0 h.g2.c331 (neg2 b32) (neg2 b26) (neg2 b33)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  exact u5x5 h.g14.c2929 (neg2 b88) b25 b56 (neg2 b60) b70

theorem d10040 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 48 ∨ v 7 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b29 : v 29 := u9x0 (d10039 v h) b22 b48 b7 b36 b5 b62 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  exact u5x5 h.g29.c4849 (neg2 b60) b22 b76 b36 b90

theorem d10041 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 7 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b22 : v 22 := u7x0 (d10040 v h) b48 b7 b36 b62 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b34 : v 34 := u4x1 h.g43.c7671 b27 b81 b48
  have b74 : v 74 := u4x1 h.g42.c7653 b27 b81 b48
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b85 : ¬ v 85 := u4x3 h.g29.c4895 (neg2 b61) b29 b36
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b39 : v 39 := u4x2 h.g35.c6451 b4 (neg2 b74) b85
  have b41 : v 41 := u11x0 (d10038 v h) (neg2 b90) b85 b29 b48 b57 b7 b36 b5 b62 b70
  have b26 : v 26 := u4x2 h.g15.c3004 (neg2 b90) b27 b70
  have b56 : v 56 := u5x2 h.g15.c2983 (neg2 b90) b27 (neg2 b60) b70
  have b53 : ¬ v 53 := u5x2 h.g15.c2992 (neg2 b90) b27 (neg2 b60) b70
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26)
  have b75 : v 75 := u5x2 h.g44.c7841 (neg2 b56) b48 b82 (neg2 b90)
  have b68 : ¬ v 68 := u4x3 h.g16.c3119 b32 b53 (neg2 b61)
  exact u5x5 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48 b68

theorem d10042 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 71 ∨ ¬ v 74 ∨ v 22 ∨ v 43 ∨ v 82 ∨ v 84 ∨ v 57 ∨ ¬ v 60 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u4x0 h.g14.c2974 b26 (neg2 b60) b70
  have b64 : v 64 := u4x3 h.g12.c2407 b22 b26 (neg2 b60)
  have b85 : ¬ v 85 := u5x0 h.g14.c2866 b22 b26 (neg2 b60) b70
  have b50 : ¬ v 50 := u5x0 h.g35.c6526 b4 (neg2 b74) b82 b89
  have b46 : v 46 := u5x4 h.g37.c6906 (neg2 b64) b4 (neg2 b74) b84
  have b39 : v 39 := u4x2 h.g35.c6451 b4 (neg2 b74) b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b49 : v 49 := u4x3 h.g22.c4008 b43 b50 b57
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d10043 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 26 ∨ ¬ v 48 ∨ ¬ v 74 ∨ v 34 ∨ v 43 ∨ v 81 ∨ v 84 ∨ v 57 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b88 : v 88 := u4x3 h.g43.c7669 b27 b34 b81
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  exact u5x5 h.g37.c6905 (neg2 b64) b4 (neg2 b74) b84 (neg2 b88)

theorem d10044 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 26 ∨ ¬ v 48 ∨ v 71 ∨ ¬ v 74 ∨ v 34 ∨ v 43 ∨ v 81 ∨ v 82 ∨ v 84 ∨ v 57 ∨ v 36 ∨ v 5 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b40 : ¬ v 40 := u11x0 (d10043 v h) (neg2 b41) (neg2 b26) (neg2 b48) (neg2 b74) b34 b43 b81 b84 b57 b4
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b42 : v 42 := u4x3 h.g19.c3540 b36 b40 b57
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g35.c6526 b4 (neg2 b74) b82 b89
  exact u4x4 h.g23.c4011 b43 b50 (neg2 b63) b49

theorem d10046 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 41 ∨ ¬ v 74 ∨ v 82 ∨ v 84 ∨ v 36 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : ¬ v 50 := u5x0 h.g35.c6527 b4 (neg2 b74) b82 (neg2 b88)
  have b64 : ¬ v 64 := u5x0 h.g37.c6905 b4 (neg2 b74) b84 (neg2 b88)
  exact u4x4 h.g19.c3526 b36 b50 b41 b64

theorem d10047 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 48 ∨ v 4 ∨ v 71 ∨ ¬ v 74 ∨ v 34 ∨ v 43 ∨ v 81 ∨ v 82 ∨ v 84 ∨ v 57 ∨ v 36 ∨ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : ¬ v 41 := u15x0 (d10044 v h) (neg2 b26) (neg2 b48) b71 (neg2 b74) b34 b43 b81 b82 b84 b57 b36 b5 b70 b4
  have b88 : ¬ v 88 := u7x0 (d10046 v h) b41 (neg2 b74) b82 b84 b36 b4
  have b27 : v 27 := u4x0 h.g43.c7669 b34 b81 b88
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b49 : v 49 := u4x3 h.g23.c4026 b43 b47 b57
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b77 : v 77 := u5x2 h.g40.c7383 (neg2 b64) b5 b84 b47
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g46.c8146 b28 (neg2 b77) b81 b88

theorem d10048 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u6x0 (d10041 v h) b7 b36 b62 b70 (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b71 : ¬ v 71 := u4x1 h.g27.c4563 b22 b36 b43
  have b48 : v 48 := u7x1 (d10040 v h) b22 b7 b36 b62 b70 (neg2 b1)
  have b26 : v 26 := u12x0 (d10042 v h) b71 (neg2 b74) b22 b43 b82 b84 b57 (neg2 b60) b7 b70 b4
  exact u14x14 (d10047 v h) (neg2 b26) (neg2 b48) b4 b71 (neg2 b74) b34 b43 b81 b82 b84 b57 b36 b5 b70

theorem d10049 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 76 ∨ ¬ v 88 ∨ v 27 ∨ ¬ v 22 ∨ ¬ v 29 ∨ v 84 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b68 : v 68 := u4x3 h.g13.c2626 (neg2 b76) b27 b26
  have b25 : v 25 := u5x1 h.g14.c2950 (neg2 b88) b26 b27 b70
  have b32 : v 32 := u4x1 h.g37.c7022 (neg2 b68) b84 (neg2 b88)
  exact u4x4 h.g2.c318 (neg2 b22) (neg2 b29) (neg2 b25) (neg2 b32)

theorem d10050 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b43 : ¬ v 43 := u6x0 (d10041 v h) b7 b36 b62 b70 (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b22 : v 22 := u6x0 (d10048 v h) b7 b36 b62 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b88 : v 88 := u4x3 h.g43.c7669 b27 b34 b81
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b71 : ¬ v 71 := u4x2 h.g30.c4941 (neg2 b63) b43 b36
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b26 : v 26 := u8x0 (d10049 v h) (neg2 b76) (neg2 b88) b27 (neg2 b22) (neg2 b29) b84 b70
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b32 : v 32 := u5x1 h.g18.c3436 (neg2 b88) b33 b34 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b85 : ¬ v 85 := u4x3 (d9514 v h) (neg2 b32) b36 (neg2 b88)
  have b28 : v 28 := u4x3 h.g13.c2610 (neg2 b76) b27 b54
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  exact u4x4 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b28) (neg2 b42)

theorem d10051 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 63 ∨ v 57 ∨ v 29 ∨ v 49 ∨ v 48 ∨ v 36 ∨ v 5 ∨ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b64 : ¬ v 64 := u5x4 h.g6.c812 (neg2 b81) b4 b5 b62
  have b55 : ¬ v 55 := u4x1 h.g19.c3530 b36 b57 (neg2 b69)
  have b54 : ¬ v 54 := u4x1 h.g15.c3043 b29 b57 b64
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b76 : ¬ v 76 := u5x0 h.g25.c4254 b48 b54 (neg2 b63) b49
  exact u4x4 h.g49.c8517 (neg2 b63) b49 b76 b83

theorem d10052 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 29 ∨ v 22 ∨ ¬ v 7 ∨ v 36 ∨ v 5 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b57 : ¬ v 57 := u5x3 h.g8.c1003 (neg2 b88) b4 b5 b70
  have b64 : v 64 := u4x3 h.g12.c2404 b22 b26 b57
  have b28 : v 28 := u4x3 h.g12.c2406 b22 b26 b57
  have b60 : v 60 := u4x2 h.g4.c515 b4 b5 (neg2 b64)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b90 : v 90 := u5x4 h.g29.c4867 (neg2 b60) b22 b29 b36
  exact u5x5 h.g15.c3001 (neg2 b90) b27 b26 (neg2 b60) b70

theorem d10053 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 63 ∨ v 57 ∨ ¬ v 88 ∨ v 29 ∨ v 49 ∨ v 48 ∨ ¬ v 7 ∨ v 36 ∨ v 62 ∨ ¬ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b42 : v 42 := u4x3 h.g49.c8541 (neg2 b63) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b55 : v 55 := u5x2 h.g26.c4440 (neg2 b83) b48 b62 b49
  have b64 : ¬ v 64 := u5x0 h.g37.c6896 b4 b77 b84 (neg2 b88)
  exact u4x4 h.g19.c3535 b36 (neg2 b55) b41 b64

theorem d10054 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 22 ∨ v 49 ∨ v 48 ∨ ¬ v 7 ∨ v 36 ∨ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b57 : ¬ v 57 := u5x3 h.g8.c1003 (neg2 b88) b4 b5 b70
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b81 : ¬ v 81 := u10x0 (d10051 v h) (neg2 b63) b57 b29 b49 b48 b36 b5 b62 b4
  have b26 : v 26 := u9x0 (d10052 v h) b29 b22 (neg2 b7) b36 b5 (neg2 b6) b70 b4
  have b35 : v 35 := u12x0 (d10053 v h) (neg2 b63) b57 (neg2 b88) b29 b49 b48 (neg2 b7) b36 b62 (neg2 b6) b4
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b41 : v 41 := u7x1 (d9721 v h) b48 b34 b29 b36 b70 b5
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  exact u4x4 h.g19.c3540 b36 b40 b57 b42

theorem d10055 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 22 ∨ ¬ v 43 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u5x0 (d10050 v h) b36 b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b29 : v 29 := u11x0 (d10054 v h) b22 b49 b48 (neg2 b7) b36 b5 b62 (neg2 b6) b70 b4
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b63 : ¬ v 63 := u6x1 (d9391 v h) (neg2 b7) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b56 : ¬ v 56 := u6x1 (d9395 v h) (neg2 b7) (neg2 b29) (neg2 b1) (neg2 b43) b42
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b71 : ¬ v 71 := u5x0 h.g20.c3629 b36 b54 b61 (neg2 b69)
  have b85 : ¬ v 85 := u5x0 h.g14.c2845 b22 b56 b63 b70
  exact u4x4 h.g34.c6439 b4 b71 (neg2 b81) b85

theorem d10056 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 43 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u5x0 (d10050 v h) b36 b62 b70 (neg2 b1)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u11x0 (d10054 v h) b22 b49 b48 (neg2 b7) b36 b5 b62 (neg2 b6) b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b81 : ¬ v 81 := u7x0 (d10055 v h) b22 (neg2 b43) b36 b62 b70 (neg2 b1)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d10057 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 29 ∨ v 28 ∨ v 27 ∨ v 48 ∨ ¬ v 7 ∨ v 36 ∨ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b85 : ¬ v 85 := u4x3 h.g31.c5111 (neg2 b69) b36 b29
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b74 : ¬ v 74 := u4x1 h.g34.c6448 b4 (neg2 b81) b85
  have b42 : v 42 := u4x2 h.g46.c8144 b28 b74 (neg2 b91)
  have b41 : v 41 := u4x2 h.g43.c7659 b27 b74 b48
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d10058 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 28 ∨ v 27 ∨ v 49 ∨ v 48 ∨ ¬ v 7 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u4x1 h.g43.c7671 b27 b81 b48
  have b35 : v 35 := u4x1 h.g46.c8157 b28 b81 b49
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d10059 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d10050 v h) b36 b62 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b22 : v 22 := u6x0 (d10056 v h) (neg2 b43) b36 b62 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b81 : v 81 := u7x0 (d10058 v h) b28 b27 b49 b48 (neg2 b7) (neg2 b6)
  have b29 : v 29 := u11x1 (d10057 v h) (neg2 b81) b28 b27 b48 (neg2 b7) b36 b5 b62 (neg2 b6) b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b41 : v 41 := u4x2 h.g43.c7677 b27 b34 b48
  have b42 : v 42 := u4x2 h.g46.c8163 b28 b35 b49
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d10060 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 77 ∨ ¬ v 46 ∨ ¬ v 85 ∨ v 88 ∨ ¬ v 69 ∨ ¬ v 81 ∨ v 34 ∨ ¬ v 7 ∨ v 36 ∨ v 62 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b42 : v 42 := u5x1 (d9286 v h) b49 (neg2 b77) b36 (neg2 b85)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b55 : ¬ v 55 := u5x2 h.g21.c3833 (neg2 b85) b36 b41 (neg2 b69)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b25 : ¬ v 25 := u4x0 h.g3.c374 (neg2 b46) (neg2 b27) (neg2 b48)
  exact u5x5 h.g13.c2739 (neg2 b81) b25 b55 b62 b28

theorem d10061 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 22 ∨ v 35 ∨ v 34 ∨ v 43 ∨ ¬ v 7 ∨ v 36 ∨ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b64 : ¬ v 64 := u5x4 h.g6.c812 (neg2 b81) b4 b5 b62
  have b88 : ¬ v 88 := u4x3 h.g34.c6449 b4 (neg2 b74) (neg2 b81)
  have b85 : v 85 := u4x3 h.g34.c6448 b4 (neg2 b74) (neg2 b81)
  have b46 : v 46 := u4x3 h.g35.c6450 b4 (neg2 b74) (neg2 b81)
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b48 : ¬ v 48 := u12x0 (d10060 v h) (neg2 b77) (neg2 b46) (neg2 b85) b88 (neg2 b69) (neg2 b81) b34 (neg2 b7) b36 b62 (neg2 b6)
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b27 : v 27 := u5x3 h.g14.c2851 (neg2 b85) b22 b56 b70
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d10062 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 81 ∨ ¬ v 74 ∨ v 35 ∨ v 34 ∨ v 43 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b88 : v 88 := u4x3 h.g43.c7669 b27 b34 b81
  have b90 : ¬ v 90 := u4x3 h.g43.c7670 b27 b34 b81
  have b57 : ¬ v 57 := u5x3 h.g8.c1003 (neg2 b88) b4 b5 b70
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b39 : v 39 := u4x2 h.g35.c6452 b4 (neg2 b74) (neg2 b88)
  have b42 : v 42 := u5x3 h.g49.c8539 (neg2 b63) b49 b35 b90
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b25 : ¬ v 25 := u4x0 h.g3.c354 (neg2 b39) (neg2 b28) (neg2 b42)
  exact u5x5 h.g14.c2932 (neg2 b88) b25 b56 b27 b70

theorem d10063 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 35 ∨ v 34 ∨ v 43 ∨ ¬ v 7 ∨ v 36 ∨ v 5 ∨ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b81 : ¬ v 81 := u12x0 (d10061 v h) b22 b35 b34 b43 (neg2 b7) b36 b5 b62 (neg2 b6) b70 b4
  have b49 : v 49 := u11x0 (d10062 v h) b81 (neg2 b74) b35 b34 b43 (neg2 b7) b5 (neg2 b6) b70 b4
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b88 : v 88 := u4x3 h.g46.c8155 b28 b35 b81
  have b57 : ¬ v 57 := u5x3 h.g8.c1003 (neg2 b88) b4 b5 b70
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b50 : v 50 := u4x1 h.g12.c2388 b22 b57 b28
  have b55 : v 55 := u5x2 h.g13.c2658 (neg2 b78) b22 b62 b28
  have b82 : v 82 := u5x3 h.g35.c6527 (neg2 b50) b4 (neg2 b74) (neg2 b88)
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d10064 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 28 ∨ v 27 ∨ ¬ v 22 ∨ v 35 ∨ v 34 ∨ ¬ v 29 ∨ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : v 26 := u4x2 h.g13.c2655 (neg2 b77) b28 b27
  have b54 : v 54 := u4x2 h.g13.c2637 (neg2 b77) b28 b27
  have b33 : ¬ v 33 := u4x3 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26)
  have b82 : ¬ v 82 := u5x0 h.g17.c3261 b33 (neg2 b54) b62 b35
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  exact u4x4 h.g18.c3463 (neg2 b89) b33 b34 b70

theorem d10065 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b7 : v 7 := u5x0 (d10050 v h) b36 b62 b70 (neg2 b1)
  have b43 : ¬ v 43 := u5x0 (d10059 v h) b36 b62 b70 (neg2 b1)
  have b29 : v 29 := u6x1 (d9926 v h) b36 b62 b43 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b22 : v 22 := u11x0 (d10063 v h) b35 b34 b43 (neg2 b7) b36 b5 b62 (neg2 b6) b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b77 : ¬ v 77 := u9x0 (d10064 v h) b28 b27 (neg2 b22) b35 b34 (neg2 b29) b62 b70
  have b69 : ¬ v 69 := u4x0 h.g31.c5094 b36 b77 b43
  have b81 : ¬ v 81 := u5x0 h.g6.c811 b4 b5 b62 b69
  have b48 : v 48 := u4x3 h.g43.c7671 b27 b34 b81
  have b49 : v 49 := u4x3 h.g46.c8157 b28 b35 b81
  exact u4x4 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7) (neg2 b49)

theorem d10066 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 88 ∨ v 29 ∨ v 82 ∨ v 84 ∨ v 7 ∨ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b50 : ¬ v 50 := u5x0 h.g35.c6527 b4 (neg2 b74) b82 (neg2 b88)
  have b64 : ¬ v 64 := u5x0 h.g37.c6905 b4 (neg2 b74) b84 (neg2 b88)
  exact u4x4 h.g15.c3037 b29 b50 (neg2 b61) b64

theorem d10067 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 85 ∨ v 29 ∨ ¬ v 43 ∨ v 84 ∨ v 57 ∨ ¬ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b40 : v 40 := u4x2 h.g38.c7108 b5 b33 b85
  have b47 : v 47 := u5x4 h.g40.c7401 (neg2 b64) b5 b33 b84
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d10068 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 48 ∨ ¬ v 43 ∨ v 22 ∨ v 81 ∨ v 82 ∨ v 84 ∨ v 7 ∨ v 41 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b88 : v 88 := u4x3 h.g27.c4564 b22 b29 b81
  have b85 : ¬ v 85 := u4x3 h.g27.c4565 b22 b29 b81
  have b26 : v 26 := u10x0 (d10035 v h) (neg2 b88) b29 b22 b82 b84 b7 b5 b70 b4
  have b74 : ¬ v 74 := u8x0 (d10066 v h) (neg2 b88) b29 b82 b84 b7 b5 b4
  have b27 : v 27 := u4x0 h.g42.c7653 b74 b81 b48
  have b33 : v 33 := u8x0 (d10067 v h) b85 b29 (neg2 b43) b84 b57 (neg2 b36) b5
  have b34 : ¬ v 34 := u4x3 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b71 : ¬ v 71 := u5x0 h.g12.c2470 b22 b54 (neg2 b60) b68
  have b78 : ¬ v 78 := u5x0 h.g16.c3148 b29 b55 b34 b69
  exact u4x4 h.g34.c6437 b4 b71 b78 (neg2 b88)

theorem d10069 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 22 ∨ v 7 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b29 : v 29 := u13x0 (d10068 v h) b48 (neg2 b43) b22 b81 b82 b84 b7 b41 (neg2 b36) b5 b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b71 : ¬ v 71 := u5x0 h.g12.c2470 b22 b54 (neg2 b60) b68
  have b78 : ¬ v 78 := u5x0 h.g13.c2656 b22 b55 b62 b69
  have b85 : ¬ v 85 := u5x0 h.g14.c2848 b22 b56 (neg2 b60) b70
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d10070 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 34 ∨ ¬ v 74 ∨ v 22 ∨ v 82 ∨ v 84 ∨ v 41 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b50 : ¬ v 50 := u5x0 h.g35.c6527 b4 (neg2 b74) b82 (neg2 b88)
  have b64 : ¬ v 64 := u5x0 h.g37.c6905 b4 (neg2 b74) b84 (neg2 b88)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d10071 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 71 ∨ ¬ v 29 ∨ v 43 ∨ v 84 ∨ v 57 ∨ ¬ v 36 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b33 : v 33 := u5x2 h.g40.c7401 (neg2 b64) b5 b84 b47
  have b40 : v 40 := u4x2 h.g38.c7092 b5 b71 b47
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10072 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 7 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u6x0 (d10069 v h) b22 b7 b62 b70 (neg2 b1)
  have b29 : v 29 := u4x1 h.g27.c4566 b22 b81 b43
  have b71 : ¬ v 71 := u4x1 h.g27.c4557 b22 b81 b43
  have b74 : v 74 := u4x1 h.g27.c4548 b22 b81 b43
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b26 : v 26 := u12x0 (d10042 v h) b71 (neg2 b74) b22 b43 b82 b84 b57 (neg2 b60) b7 b70 b4
  have b27 : v 27 := u8x0 (d10070 v h) b34 (neg2 b74) b22 b82 b84 b41 b4
  have b47 : v 47 := u8x0 (d10071 v h) b71 (neg2 b29) b43 b84 b57 (neg2 b36) b5
  have b48 : ¬ v 48 := u4x3 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b46 : v 46 := u5x1 h.g24.c4201 (neg2 b74) b54 b48 b68
  have b25 : v 25 := u5x1 h.g13.c2551 (neg2 b74) b54 (neg2 b60) b68
  exact u4x4 h.g3.c373 (neg2 b25) (neg2 b46) (neg2 b26) (neg2 b47)

theorem d10073 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 88 ∨ ¬ v 61 ∨ v 29 ∨ ¬ v 74 ∨ v 48 ∨ v 27 ∨ v 81 ∨ v 82 ∨ ¬ v 60 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : ¬ v 90 := u5x0 h.g15.c3001 b27 b26 (neg2 b60) b70
  have b75 : ¬ v 75 := u4x1 h.g39.c7174 b26 b81 b88
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b85 : v 85 := u4x3 h.g34.c6445 b4 (neg2 b74) b78
  exact u5x5 h.g17.c3334 (neg2 b85) b29 b56 (neg2 b61) b70

theorem d10074 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 7 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b22 : v 22 := u5x0 (d10072 v h) b7 b62 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b34 : v 34 := u4x1 h.g43.c7671 b27 b81 b48
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b76 : ¬ v 76 := u4x1 h.g43.c7668 b27 b41 b48
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b88 : ¬ v 88 := u8x1 (d10066 v h) (neg2 b74) b29 b82 b84 b7 b5 b4
  have b26 : v 26 := u12x0 (d10073 v h) b88 (neg2 b61) b29 (neg2 b74) b48 b27 b81 b82 (neg2 b60) b70 b4
  have b47 : ¬ v 47 := u4x3 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26)
  have b40 : ¬ v 40 := u4x3 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b26)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b50 : ¬ v 50 := u5x0 h.g46.c8164 b7 b75 b82 b89
  have b91 : ¬ v 91 := u5x0 h.g8.c1081 b7 b5 b63 b70
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  exact u5x5 h.g37.c6904 (neg2 b64) b4 (neg2 b74) b84 b91

theorem d10075 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 56 ∨ v 27 ∨ ¬ v 22 ∨ v 41 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : v 25 := u5x1 h.g14.c2932 (neg2 b88) b56 b27 b70
  have b39 : v 39 := u5x1 h.g22.c3904 (neg2 b88) b56 b41 b70
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d10076 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 ∨ v 27 ∨ ¬ v 22 ∨ v 81 ∨ v 82 ∨ v 84 ∨ v 41 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : ¬ v 68 := u4x0 h.g31.c5079 b29 b84 b43
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b88 : ¬ v 88 := u7x0 (d10075 v h) b56 b27 (neg2 b22) b41 (neg2 b36) b70
  have b74 : v 74 := u4x1 h.g42.c7651 b27 b81 b88
  have b25 : v 25 := u5x1 h.g13.c2554 (neg2 b74) b54 b27 b68
  have b39 : v 39 := u5x1 h.g20.c3715 (neg2 b74) b54 b41 b68
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d10077 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b81 : ¬ v 81 := u5x0 h.g6.c813 b4 b5 b62 b7
  have b22 : v 22 := u5x0 (d10072 v h) b7 b62 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b43 : ¬ v 43 := u5x0 (d10074 v h) b7 b62 b70 (neg2 b1)
  have b29 : v 29 := u10x0 (d10076 v h) b43 b27 (neg2 b22) b81 b82 b84 b41 (neg2 b36) b70
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b56 : v 56 := u7x1 (d10075 v h) (neg2 b88) b27 (neg2 b22) b41 (neg2 b36) b70
  have b64 : v 64 := u4x3 h.g23.c4018 b43 (neg2 b56) (neg2 b63)
  have b71 : ¬ v 71 := u4x2 h.g28.c4746 (neg2 b56) b43 b82
  have b32 : v 32 := u5x2 h.g37.c6914 (neg2 b64) b4 b84 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d10078 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 49 ∨ v 48 ∨ v 42 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u4x2 h.g45.c8028 (neg2 b69) b41 b48
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  exact u4x4 h.g47.c8298 (neg2 b54) b35 b42 b49

theorem d10079 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 82 ∨ v 49 ∨ v 48 ∨ v 42 ∨ ¬ v 7 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u4x2 h.g49.c8541 (neg2 b63) b49 b42
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b54 : ¬ v 54 := u5x0 h.g43.c7797 b34 (neg2 b76) b82 b48
  exact u4x4 h.g25.c4257 (neg2 b76) b48 b54 b49

theorem d10080 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 22 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b7 : v 7 := u4x0 (d10077 v h) b62 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b69 : ¬ v 69 := u7x0 (d10078 v h) b49 b48 b42 (neg2 b7) b41 (neg2 b6)
  have b81 : ¬ v 81 := u5x0 h.g6.c811 b4 b5 b62 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b88 : ¬ v 88 := u5x0 h.g8.c1000 b4 b5 b63 b70
  have b29 : v 29 := u4x1 h.g27.c4564 b22 b81 b88
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b28 : v 28 := u4x0 h.g46.c8155 b35 b81 b88
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d10081 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 27 ∨ v 35 ∨ ¬ v 81 ∨ v 43 ∨ v 22 ∨ v 42 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b85 : ¬ v 85 := u5x0 h.g14.c2851 b22 b56 b27 b70
  have b71 : ¬ v 71 := u5x0 h.g24.c4116 b43 b54 b61 b49
  exact u4x4 h.g34.c6439 b4 b71 (neg2 b81) b85

theorem d10082 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 35 ∨ v 64 ∨ ¬ v 81 ∨ v 43 ∨ v 22 ∨ v 42 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : v 49 := u9x0 (d10081 v h) b27 b35 (neg2 b81) b43 b22 b42 b70 b4
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b85 : ¬ v 85 := u5x0 h.g14.c2851 b22 b56 b27 b70
  exact u4x4 h.g34.c6448 b4 (neg2 b74) (neg2 b81) b85

theorem d10083 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ v 64 ∨ ¬ v 69 ∨ ¬ v 81 ∨ v 43 ∨ v 22 ∨ v 42 ∨ ¬ v 7 ∨ v 41 ∨ v 5 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : v 27 := u12x0 (d10082 v h) b35 b64 (neg2 b81) b43 b22 b42 (neg2 b7) b41 (neg2 b6) b70 b4
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b88 : v 88 := u4x3 h.g46.c8161 b28 b35 b42
  have b91 : ¬ v 91 := u4x3 h.g46.c8162 b28 b35 b42
  have b57 : ¬ v 57 := u5x3 h.g8.c1003 (neg2 b88) b4 b5 b70
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b32 : v 32 := u4x1 h.g35.c6458 b4 (neg2 b81) (neg2 b88)
  have b76 : ¬ v 76 := u4x2 h.g45.c8017 (neg2 b69) b41 b91
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b47 : v 47 := u4x1 h.g23.c4024 b43 b57 b64
  have b46 : v 46 := u4x1 h.g37.c6873 (neg2 b63) b76 (neg2 b81)
  exact u4x4 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b33) (neg2 b47)

theorem d10084 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 64 ∨ v 4 ∨ ¬ v 69 ∨ ¬ v 81 ∨ v 43 ∨ v 22 ∨ v 42 ∨ ¬ v 7 ∨ v 41 ∨ v 5 ∨ ¬ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : v 35 := u14x0 (d10083 v h) b29 b64 (neg2 b69) (neg2 b81) b43 b22 b42 (neg2 b7) b41 b5 (neg2 b6) b70 b4
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x3 h.g45.c8027 (neg2 b69) b41 b34
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b56 : v 56 := u5x2 h.g22.c3986 (neg2 b91) b42 b41 (neg2 b69)
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b57 : v 57 := u4x2 h.g23.c4015 b43 (neg2 b56) b64
  exact u5x5 h.g36.c6709 (neg2 b57) b4 b76 (neg2 b81) b90

theorem d10085 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 22 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u5x0 (d10080 v h) b22 b62 b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b7 : v 7 := u4x0 (d10077 v h) b62 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b69 : v 69 := u5x4 h.g6.c811 (neg2 b81) b4 b5 b62
  have b64 : ¬ v 64 := u5x4 h.g6.c812 (neg2 b81) b4 b5 b62
  have b29 : v 29 := u13x0 (d10084 v h) b64 b4 (neg2 b69) (neg2 b81) b43 b22 b42 (neg2 b7) b41 b5 (neg2 b6) b70
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b48 : v 48 := u4x3 h.g45.c8028 (neg2 b69) b41 b34
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  exact u5x5 h.g48.c8351 (neg2 b56) b49 b35 b42 (neg2 b91)

theorem d10086 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b7 : v 7 := u4x0 (d10077 v h) b62 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u5x0 (d10080 v h) b22 b62 b70 (neg2 b1)
  have b81 : ¬ v 81 := u5x0 (d10085 v h) b22 b62 b70 (neg2 b1)
  have b29 : v 29 := u4x1 h.g27.c4566 b22 b81 b43
  have b74 : v 74 := u4x1 h.g27.c4548 b22 b81 b43
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : v 49 := u11x0 (d10062 v h) b81 (neg2 b74) b35 b34 b43 (neg2 b7) b5 (neg2 b6) b70 b4
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b61 : v 61 := u5x3 h.g5.c622 (neg2 b74) b4 b5 b68
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  exact u5x5 h.g48.c8467 (neg2 b61) b35 b76 b42 b90

theorem d10087 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 28 ∨ v 27 ∨ v 42 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b34 : v 34 := u4x1 h.g43.c7677 b27 b41 b48
  have b35 : v 35 := u4x1 h.g46.c8163 b28 b42 b49
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d10088 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 64 ∨ v 43 ∨ v 27 ∨ ¬ v 22 ∨ v 41 ∨ ¬ v 36 ∨ v 5 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u5x3 h.g8.c1003 (neg2 b88) b4 b5 b70
  have b56 : v 56 := u7x1 (d10075 v h) (neg2 b88) b27 (neg2 b22) b41 (neg2 b36) b70
  exact u4x4 h.g23.c4015 b43 (neg2 b56) b57 b64

theorem d10089 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ v 28 ∨ v 27 ∨ v 42 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u4x1 h.g46.c8161 b28 b42 b88
  have b34 : v 34 := u4x1 h.g43.c7675 b27 b41 b88
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d10090 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10034 v h) b62 b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10065 v h) b62 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b7 : v 7 := u4x0 (d10077 v h) b62 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b22 : v 22 := u4x0 (d10086 v h) b62 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c48 (neg2 b1) (neg2 b22) (neg2 b7)
  have b43 : ¬ v 43 := u8x0 (d10087 v h) b28 b27 b42 (neg2 b7) b41 (neg2 b6) (neg2 b1)
  have b88 : v 88 := u7x0 (d10089 v h) b28 b27 b42 (neg2 b7) b41 (neg2 b6)
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b56 : v 56 := u7x1 (d10075 v h) (neg2 b88) b27 (neg2 b22) b41 (neg2 b36) b70
  have b64 : v 64 := u10x1 (d10088 v h) (neg2 b88) b43 b27 (neg2 b22) b41 (neg2 b36) b5 b70 b4
  have b49 : v 49 := u4x3 h.g23.c4020 b43 (neg2 b56) (neg2 b63)
  have b82 : ¬ v 82 := u4x0 h.g6.c839 b5 b62 (neg2 b64)
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b29 : v 29 := u4x2 h.g28.c4755 (neg2 b56) b43 b82
  have b34 : v 34 := u4x1 h.g43.c7677 b27 b41 b48
  exact u4x4 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6) (neg2 b34)

theorem d10091 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 81 ∨ v 36 ∨ v 47 ∨ ¬ v 5 ∨ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b40 : v 40 := u4x1 h.g40.c7353 (neg2 b62) b33 b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b55 : ¬ v 55 := u5x2 h.g22.c3964 (neg2 b90) b41 (neg2 b62) b70
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b57 : ¬ v 57 := u5x3 h.g6.c798 (neg2 b81) b4 b55 b7
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  exact u4x4 h.g24.c4246 (neg2 b75) b47 b48 b68

theorem d10092 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 34 ∨ ¬ v 81 ∨ v 36 ∨ v 47 ∨ v 48 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x0 h.g22.c3838 b36 b40 (neg2 b62) b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  have b32 : v 32 := u4x1 h.g35.c6457 b4 (neg2 b81) b85
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b46 : v 46 := u5x1 h.g26.c4408 (neg2 b81) b47 b48 b69
  have b56 : ¬ v 56 := u5x0 h.g44.c7840 b48 b75 b82 b89
  have b49 : v 49 := u4x3 h.g25.c4275 (neg2 b76) b48 b47
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b35 : ¬ v 35 := u4x2 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b49)
  exact u4x4 h.g18.c3474 (neg2 b90) b34 b56 b35

theorem d10093 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 36 ∨ v 47 ∨ ¬ v 5 ∨ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b34 : ¬ v 34 := u9x0 (d10091 v h) (neg2 b81) b36 b47 (neg2 b5) b48 b7 b70 (neg2 b1)
  have b40 : v 40 := u9x0 (d10092 v h) b34 (neg2 b81) b36 b47 b48 (neg2 b62) b70 b4
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  exact u5x5 h.g20.c3631 (neg2 b71) b36 b54 (neg2 b62) b68

theorem d10094 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 90 ∨ v 29 ∨ v 81 ∨ v 47 ∨ ¬ v 5 ∨ v 48 ∨ v 7 ∨ ¬ v 62 ∨ ¬ v 6 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b40 : v 40 := u4x1 h.g40.c7353 (neg2 b62) b33 b47
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b53 : ¬ v 53 := u4x2 h.g15.c2995 (neg2 b90) b27 b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b57 : ¬ v 57 := u4x2 h.g4.c501 b4 b53 b7
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  exact u4x4 h.g15.c3053 b29 b33 b57 (neg2 b68)

theorem d10095 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 47 ∨ ¬ v 5 ∨ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b81 : ¬ v 81 := u8x0 (d10093 v h) b36 b47 (neg2 b5) b48 b7 b70 (neg2 b1)
  have b29 : ¬ v 29 := u7x0 (d10019 v h) b81 b47 b48 (neg2 b5) (neg2 b6) (neg2 b1)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b33 : v 33 := u12x0 (d10094 v h) (neg2 b90) b29 b81 b47 (neg2 b5) b48 b7 (neg2 b62) (neg2 b6) b70 b4
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  exact u4x4 h.g19.c3542 b36 b40 (neg2 b62) (neg2 b69)

theorem d10096 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b36 : v 36 := u7x0 (d10095 v h) b47 (neg2 b5) b48 b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b54 : ¬ v 54 := u5x0 h.g43.c7794 b34 b75 b41 b48
  have b68 : ¬ v 68 := u5x0 h.g45.c7992 b34 (neg2 b76) b41 b48
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d10097 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 41 ∨ ¬ v 88 ∨ v 85 ∨ ¬ v 34 ∨ v 5 ∨ v 48 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : v 40 := u5x2 h.g22.c3919 (neg2 b88) b39 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g37.c6848 (neg2 b62) b39 (neg2 b88)
  have b56 : v 56 := u5x2 h.g22.c3901 (neg2 b88) b39 (neg2 b62) b70
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  exact u4x4 h.g38.c7105 b5 b33 (neg2 b82) b85

theorem d10098 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 81 ∨ v 32 ∨ ¬ v 41 ∨ ¬ v 88 ∨ ¬ v 90 ∨ ¬ v 34 ∨ v 5 ∨ v 48 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b74 : v 74 := u4x1 h.g42.c7653 b27 b81 b48
  have b76 : ¬ v 76 := u4x1 h.g43.c7662 b27 b81 b48
  have b53 : ¬ v 53 := u4x2 h.g15.c2995 (neg2 b90) b27 b70
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b83 : v 83 := u5x3 h.g36.c6815 (neg2 b61) b32 b76 (neg2 b88)
  have b67 : v 67 := u4x3 h.g16.c3118 b32 b53 (neg2 b61)
  have b35 : v 35 := u4x3 h.g16.c3120 b32 b53 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g16.c3119 b32 b53 (neg2 b61)
  have b54 : ¬ v 54 := u5x2 h.g18.c3424 (neg2 b88) b32 (neg2 b61) b70
  have b77 : v 77 := u5x2 h.g44.c7952 (neg2 b67) b27 (neg2 b83) (neg2 b90)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  exact u5x5 h.g21.c3793 (neg2 b77) b42 b54 (neg2 b62) b68

theorem d10099 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 88 ∨ v 85 ∨ ¬ v 90 ∨ ¬ v 34 ∨ v 5 ∨ v 48 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b39 : v 39 := u9x0 (d10097 v h) (neg2 b41) (neg2 b88) b85 (neg2 b34) b5 b48 (neg2 b62) b70
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b27 : v 27 := u13x0 (d10098 v h) b81 b32 (neg2 b41) (neg2 b88) (neg2 b90) (neg2 b34) b5 b48 b7 (neg2 b62) b70 b4
  have b25 : ¬ v 25 := u4x0 h.g3.c353 (neg2 b39) (neg2 b27) (neg2 b41)
  have b26 : v 26 := u5x2 h.g14.c2947 (neg2 b88) b25 (neg2 b60) b70
  have b33 : ¬ v 33 := u4x1 h.g3.c334 (neg2 b26) (neg2 b27) (neg2 b34)
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  exact u4x4 h.g38.c7108 b5 b33 b40 b85

theorem d10100 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 36 ∨ v 22 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b41 : ¬ v 41 := u11x0 (d10099 v h) (neg2 b88) b85 (neg2 b90) (neg2 b34) b5 b48 b7 (neg2 b62) b70 b4
  have b55 : ¬ v 55 := u5x2 h.g22.c3964 (neg2 b90) b41 (neg2 b62) b70
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b82 : ¬ v 82 := u4x2 h.g38.c7096 b5 (neg2 b75) b85
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b69 : v 69 := u5x4 h.g16.c3145 (neg2 b78) b29 b55 (neg2 b61)
  exact u8x8 (d10037 v h) (neg2 b69) b41 b29 b48 b82 b57 b7 b36

theorem d10101 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 81 ∨ v 34 ∨ v 36 ∨ v 22 ∨ v 57 ∨ v 5 ∨ v 48 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b88 : v 88 := u4x3 h.g27.c4570 b22 b29 b36
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b68 : v 68 := u5x4 h.g20.c3631 (neg2 b71) b36 b54 (neg2 b62)
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b50 : v 50 := u4x1 h.g15.c3035 b29 b57 (neg2 b68)
  exact u5x5 h.g35.c6521 (neg2 b50) b4 b75 (neg2 b81) (neg2 b88)

theorem d10102 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 29 ∨ ¬ v 81 ∨ v 34 ∨ v 36 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b32 : v 32 := u4x1 h.g35.c6458 b4 (neg2 b81) (neg2 b88)
  have b71 : v 71 := u4x1 h.g34.c6440 b4 (neg2 b81) (neg2 b88)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b69 : v 69 := u5x4 h.g26.c4399 (neg2 b81) b46 (neg2 b56) b48
  exact u5x5 h.g20.c3632 (neg2 b71) b36 b54 (neg2 b62) (neg2 b69)

theorem d10103 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 34 ∨ v 36 ∨ v 22 ∨ v 57 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u11x0 (d10101 v h) (neg2 b81) b34 b36 b22 b57 b5 b48 (neg2 b62) b70 b4
  have b88 : ¬ v 88 := u10x0 (d10102 v h) (neg2 b29) (neg2 b81) b34 b36 b48 (neg2 b43) (neg2 b62) b70 b4
  have b74 : v 74 := u4x1 h.g27.c4552 b22 b36 b88
  have b85 : v 85 := u4x3 h.g34.c6448 b4 (neg2 b74) (neg2 b81)
  have b46 : v 46 := u4x3 h.g35.c6450 b4 (neg2 b74) (neg2 b81)
  have b55 : ¬ v 55 := u5x2 h.g21.c3829 (neg2 b85) b36 (neg2 b62) b70
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  exact u5x5 h.g16.c3230 (neg2 b81) b32 b55 b34 (neg2 b68)

theorem d10104 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 34 ∨ v 36 ∨ v 22 ∨ ¬ v 60 ∨ v 5 ∨ v 48 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b42 : v 42 := u5x4 h.g20.c3633 (neg2 b71) b36 b54 (neg2 b62)
  have b28 : v 28 := u5x4 h.g12.c2472 (neg2 b71) b22 b54 (neg2 b60)
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d10105 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 82 ∨ ¬ v 29 ∨ v 34 ∨ v 36 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b33 : v 33 := u4x1 h.g38.c7105 b5 (neg2 b82) b85
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  exact u5x5 h.g20.c3632 (neg2 b71) b36 b54 (neg2 b62) (neg2 b69)

theorem d10106 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 41 ∨ ¬ v 27 ∨ v 36 ∨ v 22 ∨ ¬ v 60 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : v 40 := u5x2 h.g22.c3838 (neg2 b85) b36 (neg2 b62) b70
  have b26 : v 26 := u5x2 h.g14.c2866 (neg2 b85) b22 (neg2 b60) b70
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d10107 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 27 ∨ v 34 ∨ v 36 ∨ v 22 ∨ ¬ v 60 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b29 : v 29 := u11x0 (d10104 v h) (neg2 b41) (neg2 b27) b34 b36 b22 (neg2 b60) b5 b48 (neg2 b62) b70
  have b85 : ¬ v 85 := u8x0 (d10106 v h) (neg2 b41) (neg2 b27) b36 b22 (neg2 b60) (neg2 b62) b70
  have b82 : ¬ v 82 := u10x1 (d10105 v h) b85 (neg2 b29) b34 b36 b5 b48 (neg2 b43) (neg2 b62) b70
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  exact u4x4 h.g45.c7995 (neg2 b68) b34 b84 b48

theorem d10108 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 34 ∨ v 70 ∨ v 36 ∨ v 22 ∨ ¬ v 60 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : ¬ v 41 := u12x0 (d10107 v h) (neg2 b27) b34 b36 b22 (neg2 b60) b5 b48 (neg2 b43) b7 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b78 : ¬ v 78 := u5x0 h.g13.c2659 b22 b55 (neg2 b60) b69
  have b71 : ¬ v 71 := u5x0 h.g20.c3631 b36 b54 (neg2 b62) b68
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d10109 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 22 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b34 : ¬ v 34 := u7x0 (d10100 v h) b36 b22 (neg2 b43) b7 b70 (neg2 b1)
  have b81 : ¬ v 81 := u11x0 (d10103 v h) b34 b36 b22 b57 b5 b48 (neg2 b43) (neg2 b62) b70 b4
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  exact u11x11 (d10108 v h) (neg2 b27) b34 b70 b36 b22 (neg2 b60) b5 b48 (neg2 b43) b7 (neg2 b62)

theorem d10110 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 81 ∨ v 29 ∨ v 41 ∨ ¬ v 36 ∨ v 22 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b85 : v 85 := u4x3 h.g34.c6448 b4 (neg2 b74) (neg2 b81)
  have b46 : v 46 := u4x3 h.g35.c6450 b4 (neg2 b74) (neg2 b81)
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b54 : ¬ v 54 := u5x2 h.g17.c3343 (neg2 b85) b29 (neg2 b61) b70
  have b56 : v 56 := u5x2 h.g14.c2851 (neg2 b85) b22 b27 b70
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  exact u5x5 h.g20.c3716 (neg2 b74) b39 b54 b41 (neg2 b69)

theorem d10111 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 75 ∨ v 76 ∨ ¬ v 27 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 34 ∨ v 22 ∨ ¬ v 60 ∨ v 5 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b32 : v 32 := u4x1 h.g35.c6457 b4 (neg2 b81) b85
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b25 : ¬ v 25 := u4x0 h.g3.c332 (neg2 b32) (neg2 b27) (neg2 b34)
  have b88 : v 88 := u4x3 h.g27.c4567 b22 b29 (neg2 b78)
  exact u5x5 h.g36.c6791 (neg2 b60) b25 b76 (neg2 b81) (neg2 b88)

theorem d10112 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 27 ∨ ¬ v 81 ∨ v 29 ∨ ¬ v 34 ∨ v 41 ∨ v 22 ∨ v 5 ∨ v 48 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b85 : v 85 := u11x0 (d10111 v h) (neg2 b75) b76 (neg2 b27) (neg2 b81) b29 (neg2 b34) b22 (neg2 b60) b5 b4
  have b33 : v 33 := u5x2 h.g18.c3352 (neg2 b85) b29 (neg2 b61) b70
  have b26 : v 26 := u5x2 h.g14.c2866 (neg2 b85) b22 (neg2 b60) b70
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27) (neg2 b34)

theorem d10113 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ v 29 ∨ ¬ v 34 ∨ v 41 ∨ ¬ v 36 ∨ v 22 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b27 : v 27 := u12x0 (d10110 v h) (neg2 b81) b29 b41 (neg2 b36) b22 b5 b48 (neg2 b43) b7 b70 b4
  have b56 : ¬ v 56 := u12x0 (d10112 v h) (neg2 b27) (neg2 b81) b29 (neg2 b34) b41 b22 b5 b48 b7 b70 b4
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x0 h.g14.c2848 b22 b56 (neg2 b60) b70
  have b78 : ¬ v 78 := u5x3 h.g29.c4864 (neg2 b60) b22 b29 b90
  have b83 : v 83 := u5x3 h.g29.c4861 (neg2 b60) b22 b29 b90
  have b32 : v 32 := u4x1 h.g35.c6457 b4 (neg2 b81) b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b55 : ¬ v 55 := u5x0 h.g44.c7818 b41 b75 (neg2 b83) b48
  have b49 : v 49 := u4x3 h.g26.c4446 (neg2 b83) b48 b55
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b69 : ¬ v 69 := u5x0 h.g45.c8007 b41 b77 (neg2 b83) b48
  exact u5x5 h.g26.c4390 (neg2 b81) b46 b55 b48 b69

theorem d10114 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 88 ∨ v 29 ∨ v 41 ∨ ¬ v 36 ∨ v 22 ∨ v 5 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b39 : v 39 := u4x2 h.g35.c6452 b4 (neg2 b74) (neg2 b88)
  have b90 : v 90 := u5x4 h.g29.c4864 (neg2 b60) b22 b29 (neg2 b78)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b55 : ¬ v 55 := u5x2 h.g22.c3964 (neg2 b90) b41 (neg2 b62) b70
  have b68 : v 68 := u5x4 h.g24.c4207 (neg2 b74) b46 (neg2 b56) (neg2 b63)
  exact u5x5 h.g16.c3146 (neg2 b78) b29 b55 (neg2 b61) (neg2 b68)

theorem d10115 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 85 ∨ ¬ v 88 ∨ v 29 ∨ v 41 ∨ ¬ v 36 ∨ v 22 ∨ ¬ v 60 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b39 : v 39 := u4x1 h.g37.c6848 (neg2 b62) b76 (neg2 b88)
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b90 : v 90 := u5x4 h.g29.c4864 (neg2 b60) b22 b29 (neg2 b78)
  have b67 : v 67 := u4x3 h.g23.c4102 b46 (neg2 b56) b48
  have b55 : ¬ v 55 := u5x2 h.g22.c3964 (neg2 b90) b41 (neg2 b62) b70
  exact u5x5 h.g13.c2660 (neg2 b78) b22 b55 (neg2 b60) (neg2 b67)

theorem d10116 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 22 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d10109 v h) b22 (neg2 b43) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b81 : ¬ v 81 := u13x0 (d10113 v h) b29 (neg2 b34) b41 (neg2 b36) b22 b5 b48 (neg2 b43) b7 (neg2 b62) b70 b4
  have b88 : v 88 := u4x3 h.g27.c4564 b22 b29 b81
  have b85 : ¬ v 85 := u4x3 h.g27.c4565 b22 b29 b81
  have b74 : ¬ v 74 := u12x0 (d10114 v h) (neg2 b88) b29 b41 (neg2 b36) b22 b5 (neg2 b43) b7 (neg2 b62) b70 b4
  have b27 : v 27 := u4x0 h.g42.c7653 b74 b81 b48
  have b56 : ¬ v 56 := u13x0 (d10115 v h) b85 (neg2 b88) b29 b41 (neg2 b36) b22 (neg2 b60) b5 b48 (neg2 b43) (neg2 b62) b70
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b25 : v 25 := u5x1 h.g14.c2929 (neg2 b88) b56 (neg2 b60) b70
  have b78 : ¬ v 78 := u5x3 h.g29.c4864 (neg2 b60) b22 b29 b90
  have b32 : ¬ v 32 := u4x1 h.g3.c332 (neg2 b25) (neg2 b27) (neg2 b34)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d10117 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b36 : v 36 := u6x0 (d10109 v h) b22 (neg2 b43) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b34 : ¬ v 34 := u6x0 (d10116 v h) b22 (neg2 b43) b7 b70 (neg2 b1)
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b76 : ¬ v 76 := u5x0 h.g21.c3766 b41 b54 (neg2 b62) b68
  exact u5x5 h.g29.c4843 (neg2 b60) b22 b76 b83 b90

theorem d10118 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ ¬ v 41 ∨ v 47 ∨ v 53 ∨ ¬ v 56 ∨ v 29 ∨ ¬ v 34 ∨ v 57 ∨ v 48 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b42 : v 42 := u4x3 h.g20.c3606 b39 b53 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g20.c3605 b39 b53 (neg2 b62)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b76 : ¬ v 76 := u4x2 h.g44.c7851 (neg2 b56) b48 b82
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u4x4 h.g40.c7335 (neg2 b62) b40 b76 b47

theorem d10119 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 47 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 27 ∨ v 5 ∨ v 48 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b53 : ¬ v 53 := u4x2 h.g15.c2995 (neg2 b90) b27 b70
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b56 : v 56 := u5x2 h.g15.c2983 (neg2 b90) b27 (neg2 b60) b70
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b39 : v 39 := u10x0 (d10118 v h) (neg2 b41) b47 b53 (neg2 b56) b29 (neg2 b34) b57 b48 (neg2 b62)
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b74 : v 74 := u4x1 h.g42.c7653 b27 b81 b48
  have b76 : ¬ v 76 := u4x1 h.g43.c7662 b27 b81 b48
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b40 : v 40 := u4x1 h.g40.c7335 (neg2 b62) b76 b47
  have b35 : v 35 := u4x3 h.g16.c3120 b32 b53 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g16.c3119 b32 b53 (neg2 b61)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b89 : ¬ v 89 := u4x0 h.g18.c3460 b33 (neg2 b61) b70
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  exact u5x5 h.g46.c8170 (neg2 b50) b7 b75 b42 b89

theorem d10120 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 36 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b22 : v 22 := u5x0 (d10117 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b26 : v 26 := u4x2 h.g15.c3004 (neg2 b90) b27 b70
  have b56 : v 56 := u5x2 h.g15.c2983 (neg2 b90) b27 (neg2 b60) b70
  have b47 : ¬ v 47 := u4x3 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26)
  have b41 : ¬ v 41 := u12x0 (d10119 v h) b47 b29 (neg2 b34) b36 b27 b5 b48 b7 (neg2 b62) b70 b4
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b55 : ¬ v 55 := u5x2 h.g22.c3964 (neg2 b90) b41 (neg2 b62) b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b78 : v 78 := u4x2 h.g34.c6445 b4 (neg2 b74) b85
  have b68 : ¬ v 68 := u5x4 h.g16.c3146 (neg2 b78) b29 b55 (neg2 b61)
  exact u5x5 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48 b68

theorem d10121 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 34 ∨ v 36 ∨ v 27 ∨ ¬ v 22 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : v 81 := u4x2 h.g43.c7671 b27 b34 b48
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b26 : v 26 := u4x2 h.g15.c3004 (neg2 b90) b27 b70
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : ¬ v 69 := u5x4 h.g20.c3632 (neg2 b71) b36 b54 (neg2 b62)
  have b47 : ¬ v 47 := u4x3 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26)
  exact u4x4 h.g26.c4435 (neg2 b82) b47 b48 b69

theorem d10122 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 29 ∨ ¬ v 81 ∨ v 34 ∨ v 36 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b85 : v 85 := u10x0 (d10105 v h) (neg2 b82) (neg2 b29) b34 b36 b5 b48 (neg2 b43) (neg2 b62) b70
  have b71 : ¬ v 71 := u4x2 h.g30.c4913 (neg2 b62) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b46 : v 46 := u4x3 h.g34.c6441 b4 b71 (neg2 b81)
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  exact u4x4 h.g16.c3140 b32 b33 b34 (neg2 b68)

theorem d10123 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b22 : v 22 := u5x0 (d10117 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b34 : ¬ v 34 := u6x0 (d10120 v h) b36 (neg2 b43) b7 b70 (neg2 b1)
  have b81 : v 81 := u4x2 h.g43.c7671 b27 b34 b48
  have b29 : v 29 := u10x0 (d10121 v h) b34 b36 b27 (neg2 b22) b48 (neg2 b43) (neg2 b62) b70 b4
  have b56 : ¬ v 56 := u11x0 (d10122 v h) (neg2 b29) (neg2 b81) b34 b36 b5 b48 (neg2 b43) (neg2 b62) b70 b4
  have b85 : ¬ v 85 := u5x0 h.g21.c3820 b36 b56 (neg2 b62) b70
  have b90 : ¬ v 90 := u4x0 h.g15.c2986 b27 b56 b70
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  exact u4x4 h.g29.c4912 (neg2 b62) b36 (neg2 b71) b90

theorem d10125 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 75 ∨ ¬ v 56 ∨ ¬ v 74 ∨ ¬ v 36 ∨ v 5 ∨ ¬ v 43 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u4x2 h.g35.c6451 b4 (neg2 b74) b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7096 b5 (neg2 b75) b85
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  exact u4x4 h.g36.c6690 (neg2 b56) b46 (neg2 b74) b82

theorem d10126 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 29 ∨ ¬ v 61 ∨ ¬ v 74 ∨ v 41 ∨ ¬ v 36 ∨ v 5 ∨ v 48 ∨ ¬ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b85 : v 85 := u8x0 (d10125 v h) (neg2 b75) (neg2 b56) (neg2 b74) (neg2 b36) b5 (neg2 b43) b4
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b54 : ¬ v 54 := u5x2 h.g17.c3343 (neg2 b85) b29 (neg2 b61) b70
  have b49 : v 49 := u4x3 h.g26.c4455 (neg2 b83) b48 (neg2 b56)
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  exact u5x5 h.g21.c3797 (neg2 b77) b42 b54 b41 (neg2 b69)

theorem d10127 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b5 : ¬ v 5 := u5x0 (d10096 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b22 : v 22 := u5x0 (d10117 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b36 : v 36 := u5x0 (d10123 v h) (neg2 b43) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b74 : v 74 := u4x1 h.g43.c7659 b27 b41 b48
  have b34 : v 34 := u4x1 h.g43.c7677 b27 b41 b48
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b56 : ¬ v 56 := u11x0 (d10126 v h) b29 (neg2 b61) (neg2 b74) b41 (neg2 b36) b5 b48 (neg2 b43) b70 b4
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3334 b29 b56 (neg2 b61) b70
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  exact u4x4 h.g34.c6445 b4 (neg2 b74) b78 b85

theorem d10128 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 48 ∨ v 36 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b40 : v 40 := u4x1 h.g40.c7351 (neg2 b62) b33 b90
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b54 : ¬ v 54 := u5x0 h.g43.c7801 b34 (neg2 b76) b41 b89
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  exact u4x4 h.g45.c8060 b7 b71 (neg2 b84) (neg2 b91)

theorem d10129 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 41 ∨ ¬ v 74 ∨ v 5 ∨ ¬ v 48 ∨ v 71 ∨ v 36 ∨ v 43 ∨ v 7 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b39 : v 39 := u5x3 h.g37.c6910 (neg2 b64) b4 (neg2 b74) b91
  have b82 : ¬ v 82 := u5x3 h.g40.c7393 (neg2 b64) b5 (neg2 b75) b91
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  exact u4x4 h.g36.c6690 (neg2 b56) b46 (neg2 b74) b82

theorem d10130 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 22 ∨ v 5 ∨ ¬ v 48 ∨ v 34 ∨ v 71 ∨ v 36 ∨ v 43 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b26 : ¬ v 26 := u14x0 (d10047 v h) (neg2 b48) b4 b71 (neg2 b74) b34 b43 b81 b82 b84 b57 b36 b5 b70
  exact u12x12 (d10042 v h) b26 b71 (neg2 b74) b22 b43 b82 b84 b57 (neg2 b60) b7 b70 b4

theorem d10131 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 53 ∨ v 55 ∨ ¬ v 85 ∨ ¬ v 74 ∨ v 22 ∨ ¬ v 60 ∨ v 34 ∨ v 36 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u4x2 h.g34.c6446 b4 (neg2 b74) (neg2 b88)
  have b32 : ¬ v 32 := u4x0 (d9514 v h) b36 (neg2 b88) (neg2 b85)
  have b67 : ¬ v 67 := u5x4 h.g13.c2660 (neg2 b78) b22 b55 (neg2 b60)
  exact u4x4 h.g16.c3121 b32 b53 b34 b67

theorem d10132 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 5 ∨ ¬ v 48 ∨ v 34 ∨ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b85 : v 85 := u11x0 (d10130 v h) b22 b5 (neg2 b48) b34 b71 b36 b43 b7 b70 b4
  have b55 : ¬ v 55 := u5x2 h.g21.c3829 (neg2 b85) b36 (neg2 b62) b70
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b26 : v 26 := u5x2 h.g14.c2866 (neg2 b85) b22 (neg2 b60) b70
  have b53 : ¬ v 53 := u5x2 h.g14.c2857 (neg2 b85) b22 (neg2 b60) b70
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b41 : ¬ v 41 := u10x1 (d10129 v h) (neg2 b56) (neg2 b74) b5 (neg2 b48) b71 b36 b43 b7 b4
  have b88 : ¬ v 88 := u10x0 (d10131 v h) b53 b55 (neg2 b85) (neg2 b74) b22 (neg2 b60) b34 b36 b4
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  exact u5x5 h.g13.c2661 (neg2 b78) b22 b55 (neg2 b60) b28

theorem d10133 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 41 ∨ v 27 ∨ ¬ v 22 ∨ v 57 ∨ v 5 ∨ ¬ v 48 ∨ v 34 ∨ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b84 : v 84 := u5x3 h.g40.c7390 (neg2 b64) b5 (neg2 b75) b91
  have b35 : v 35 := u4x1 h.g17.c3312 (neg2 b84) b55 b34
  have b28 : v 28 := u4x1 h.g14.c2826 (neg2 b84) b55 b27
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d10134 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 27 ∨ ¬ v 22 ∨ v 57 ∨ v 5 ∨ ¬ v 48 ∨ v 34 ∨ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b56 : ¬ v 56 := u12x0 (d10133 v h) (neg2 b41) b27 (neg2 b22) b57 b5 (neg2 b48) b34 b36 b43 b7 (neg2 b62)
  have b85 : ¬ v 85 := u5x0 h.g21.c3820 b36 b56 (neg2 b62) b70
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u4x4 h.g23.c4026 b43 b47 b57 b49

theorem d10135 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 81 ∨ v 41 ∨ ¬ v 22 ∨ v 34 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 36 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b54 : v 54 := u4x2 h.g21.c3770 (neg2 b76) b41 (neg2 b69)
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b35 : v 35 := u4x1 h.g19.c3510 (neg2 b91) (neg2 b54) b34
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d10136 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 36 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u6x0 (d10128 v h) (neg2 b48) b36 b7 b70 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b22 : v 22 := u10x0 (d10132 v h) b5 (neg2 b48) b34 b36 b43 b7 (neg2 b62) b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b41 : ¬ v 41 := u12x0 (d10134 v h) b27 (neg2 b22) b57 b5 (neg2 b48) b34 b36 b43 b7 (neg2 b62) b70
  have b88 : v 88 := u4x3 h.g43.c7666 b27 (neg2 b76) b41
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b81 : ¬ v 81 := u4x2 h.g34.c6440 b4 b71 (neg2 b88)
  have b78 : v 78 := u4x2 h.g34.c6437 b4 b71 (neg2 b88)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b69 : ¬ v 69 := u9x0 (d10135 v h) b81 b41 (neg2 b22) b34 (neg2 b76) (neg2 b29) b36 b43
  have b56 : ¬ v 56 := u5x2 h.g25.c4315 (neg2 b78) b43 (neg2 b63) b69
  have b55 : v 55 := u5x2 h.g25.c4306 (neg2 b78) b43 (neg2 b63) b69
  have b32 : v 32 := u5x1 h.g18.c3418 (neg2 b88) b56 b34 b70
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  exact u8x8 (d9489 v h) b41 b34 (neg2 b76) (neg2 b62) (neg2 b39) (neg2 b75) (neg2 b55) (neg2 b32)

theorem d10137 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 48 ∨ v 34 ∨ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  exact u5x5 h.g25.c4309 (neg2 b78) b43 b55 b48 b69

theorem d10138 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u4x4 h.g40.c7351 (neg2 b62) b40 b33 b90

theorem d10139 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 61 ∨ v 57 ∨ v 5 ∨ v 48 ∨ v 34 ∨ ¬ v 76 ∨ v 36 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b47 : v 47 := u4x3 h.g38.c7098 b5 (neg2 b75) (neg2 b82)
  have b91 : v 91 := u5x4 h.g40.c7393 (neg2 b64) b5 (neg2 b75) (neg2 b82)
  have b35 : v 35 := u4x1 h.g48.c8480 (neg2 b61) b83 (neg2 b91)
  have b33 : v 33 := u4x1 h.g17.c3275 (neg2 b82) b34 (neg2 b68)
  exact u4x4 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35) (neg2 b49)

theorem d10140 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 5 ∨ v 48 ∨ v 34 ∨ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b41 : v 41 := u7x0 (d10137 v h) b48 b34 b36 b43 b7 (neg2 b62)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b56 : ¬ v 56 := u9x0 (d10139 v h) (neg2 b61) b57 b5 b48 b34 (neg2 b76) b36 b43
  have b85 : ¬ v 85 := u5x0 h.g21.c3820 b36 b56 (neg2 b62) b70
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b26 : v 26 := u12x0 (d10042 v h) b71 (neg2 b74) b22 b43 b82 b84 b57 (neg2 b60) b7 b70 b4
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d10141 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b29 : v 29 := u4x2 h.g30.c4923 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b48 : ¬ v 48 := u5x0 (d10136 v h) b36 b7 b70 (neg2 b1)
  have b41 : v 41 := u7x0 (d10137 v h) b48 b34 b36 b43 b7 (neg2 b62)
  have b5 : ¬ v 5 := u5x0 (d10138 v h) (neg2 b41) (neg2 b29) b70 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b22 : v 22 := u10x0 (d10140 v h) b5 b48 b34 b36 b43 b7 (neg2 b62) b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b81 : v 81 := u4x2 h.g43.c7662 b27 (neg2 b76) b48
  have b85 : v 85 := u4x3 h.g34.c6439 b4 b71 (neg2 b81)
  have b56 : v 56 := u5x2 h.g21.c3820 (neg2 b85) b36 (neg2 b62) b70
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b61 : ¬ v 61 := u9x1 (d10139 v h) (neg2 b56) b57 b5 b48 b34 (neg2 b76) b36 b43
  exact u4x4 h.g5.c651 (neg2 b75) b5 b61 b7

theorem d10142 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b29 : ¬ v 29 := u6x0 (d9991 v h) (neg2 b36) (neg2 b5) (neg2 b62) b70 (neg2 b1)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b68 : v 68 := u5x4 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62)
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  exact u5x5 h.g46.c8167 (neg2 b50) b7 b75 (neg2 b84) b89

theorem d10143 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 22 ∨ v 29 ∨ ¬ v 34 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ v 43 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b78 : ¬ v 78 := u5x3 h.g29.c4866 (neg2 b60) b22 b29 b43
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b26 : v 26 := u5x2 h.g14.c2866 (neg2 b85) b22 (neg2 b60) b70
  have b74 : ¬ v 74 := u5x2 h.g37.c6907 (neg2 b64) b4 (neg2 b81) b91
  have b75 : ¬ v 75 := u5x2 h.g40.c7393 (neg2 b64) b5 (neg2 b82) b91
  have b88 : ¬ v 88 := u5x4 h.g35.c6521 (neg2 b50) b4 b75 (neg2 b81)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  exact u4x4 h.g43.c7657 b27 b74 b41 b88

theorem d10144 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 29 ∨ ¬ v 34 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ v 43 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b78 : ¬ v 78 := u5x3 h.g29.c4866 (neg2 b60) b22 b29 b43
  have b56 : ¬ v 56 := u11x0 (d10143 v h) b22 b29 (neg2 b34) b5 (neg2 b48) b41 b43 b7 b70 b4
  have b85 : ¬ v 85 := u5x0 h.g14.c2848 b22 b56 (neg2 b60) b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  exact u4x4 h.g23.c4026 b43 b47 b57 b49

theorem d10145 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 27 ∨ ¬ v 22 ∨ v 29 ∨ ¬ v 34 ∨ v 57 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g29.c4758 (neg2 b56) b43 b29
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b77 : v 77 := u5x2 h.g40.c7384 (neg2 b64) b5 (neg2 b82) b91
  have b42 : v 42 := u4x1 h.g21.c3795 (neg2 b77) b54 (neg2 b62)
  have b28 : v 28 := u4x1 h.g13.c2637 (neg2 b77) b54 b27
  exact u4x4 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28) (neg2 b42)

theorem d10146 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10142 v h) (neg2 b48) b7 b70 (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b29 : ¬ v 29 := u4x1 h.g0.c68 (neg2 b1) (neg2 b6) (neg2 b34)
  have b22 : v 22 := u10x0 (d10144 v h) b29 (neg2 b34) b5 (neg2 b48) b41 b43 b7 b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b56 : ¬ v 56 := u12x0 (d10145 v h) b27 (neg2 b22) b29 (neg2 b34) b57 b5 (neg2 b48) (neg2 b36) b43 b7 (neg2 b62)
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b88 : ¬ v 88 := u7x0 (d10075 v h) b56 b27 (neg2 b22) b41 (neg2 b36) b70
  have b74 : v 74 := u4x1 h.g43.c7657 b27 b41 b88
  have b76 : ¬ v 76 := u4x1 h.g43.c7666 b27 b41 b88
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b78 : ¬ v 78 := u5x3 h.g29.c4873 (neg2 b61) b29 b76 b90
  have b85 : ¬ v 85 := u5x0 h.g17.c3334 b29 b56 (neg2 b61) b70
  exact u4x4 h.g34.c6445 b4 (neg2 b74) b78 b85

theorem d10147 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 56 ∨ ¬ v 81 ∨ v 78 ∨ v 34 ∨ v 5 ∨ v 41 ∨ v 43 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b71 : v 71 := u4x1 h.g34.c6440 b4 (neg2 b81) (neg2 b88)
  have b77 : v 77 := u5x2 h.g37.c6899 (neg2 b64) b4 (neg2 b81) (neg2 b88)
  have b68 : v 68 := u5x4 h.g24.c4126 (neg2 b71) b43 (neg2 b56) (neg2 b63)
  have b91 : ¬ v 91 := u4x3 h.g45.c8066 b7 (neg2 b77) b78
  exact u4x4 h.g45.c7999 (neg2 b68) b34 b41 b91

theorem d10148 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 22 ∨ v 29 ∨ v 34 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ v 43 ∨ v 7 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b78 : ¬ v 78 := u5x3 h.g29.c4866 (neg2 b60) b22 b29 b43
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b88 : ¬ v 88 := u11x0 (d10147 v h) (neg2 b56) (neg2 b81) b78 b34 b5 b41 b43 b7 b70 b4
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b75 : ¬ v 75 := u10x0 (d9695 v h) b43 (neg2 b48) b78 (neg2 b27) b34 b88 b29 b70 b5
  have b26 : v 26 := u4x1 h.g12.c2406 b22 b57 b28
  have b50 : v 50 := u4x1 h.g12.c2388 b22 b57 b28
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b89 : v 89 := u5x4 h.g35.c6520 (neg2 b50) b4 b75 (neg2 b81)
  have b77 : v 77 := u5x2 h.g40.c7386 (neg2 b64) b5 (neg2 b82) b47
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b76 : v 76 := u5x2 h.g40.c7358 (neg2 b63) b47 (neg2 b82) (neg2 b89)
  have b91 : ¬ v 91 := u4x3 h.g45.c8066 b7 (neg2 b77) b78
  have b69 : v 69 := u4x3 h.g26.c4432 (neg2 b82) b47 (neg2 b63)
  exact u4x4 h.g45.c8017 (neg2 b69) b41 (neg2 b76) b91

theorem d10149 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 77 ∨ v 75 ∨ ¬ v 81 ∨ v 22 ∨ v 34 ∨ v 41 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b64 : ¬ v 64 := u5x0 h.g37.c6899 b4 b77 (neg2 b81) (neg2 b88)
  have b50 : ¬ v 50 := u5x0 h.g35.c6521 b4 b75 (neg2 b81) (neg2 b88)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d10150 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 35 ∨ ¬ v 32 ∨ v 90 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b42 : v 42 := u4x1 h.g48.c8494 (neg2 b62) b76 b90
  exact u4x4 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b35) (neg2 b42)

theorem d10151 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 27 ∨ v 75 ∨ ¬ v 81 ∨ v 22 ∨ v 57 ∨ v 5 ∨ ¬ v 48 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b50 : ¬ v 50 := u5x0 h.g35.c6521 b4 b75 (neg2 b81) (neg2 b88)
  exact u7x7 (d9323 v h) b50 b57 (neg2 b63) b43 (neg2 b48) b22 (neg2 b27)

theorem d10152 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 76 ∨ ¬ v 35 ∨ ¬ v 32 ∨ ¬ v 71 ∨ v 22 ∨ v 29 ∨ ¬ v 60 ∨ v 41 ∨ v 43 ∨ ¬ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b53 : ¬ v 53 := u5x0 h.g28.c4674 b22 b29 b82 b43
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b67 : ¬ v 67 := u5x4 h.g12.c2471 (neg2 b71) b22 b54 (neg2 b60)
  have b42 : v 42 := u5x4 h.g21.c3768 (neg2 b76) b41 b54 (neg2 b62)
  have b39 : v 39 := u4x0 h.g20.c3604 b53 (neg2 b62) b67
  exact u4x4 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b35) (neg2 b42)

theorem d10153 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 29 ∨ v 34 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b78 : ¬ v 78 := u5x3 h.g29.c4866 (neg2 b60) b22 b29 b43
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b56 : ¬ v 56 := u11x0 (d10148 v h) b22 b29 b34 b5 (neg2 b48) b41 b43 b7 b70 b4
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x0 h.g14.c2848 b22 b56 (neg2 b60) b70
  have b71 : v 71 := u4x1 h.g34.c6439 b4 (neg2 b81) b85
  have b32 : v 32 := u4x1 h.g35.c6457 b4 (neg2 b81) b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6448 b4 (neg2 b81) b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b27 : v 27 := u8x0 (d10149 v h) b77 b75 (neg2 b81) b22 b34 b41 b4
  have b76 : v 76 := u5x0 (d10150 v h) (neg2 b35) (neg2 b32) b90 (neg2 b62)
  have b88 : ¬ v 88 := u11x0 (d10151 v h) (neg2 b27) b75 (neg2 b81) b22 b57 b5 (neg2 b48) b43 b70 b4
  have b82 : v 82 := u11x0 (d10152 v h) (neg2 b76) (neg2 b35) (neg2 b32) (neg2 b71) b22 b29 (neg2 b60) b41 b43 (neg2 b62)
  have b26 : v 26 := u4x0 h.g39.c7168 b74 (neg2 b82) b88
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  exact u5x5 h.g40.c7386 (neg2 b64) b5 b77 (neg2 b82) b47

theorem d10154 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u5x0 (d10146 v h) (neg2 b48) b7 b70 (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10142 v h) (neg2 b48) b7 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b22 : v 22 := u11x0 (d10153 v h) b29 b34 b5 (neg2 b48) b41 b43 b7 (neg2 b62) b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b56 : v 56 := u7x1 (d10075 v h) (neg2 b88) b27 (neg2 b22) b41 (neg2 b36) b70
  have b64 : v 64 := u10x1 (d10088 v h) (neg2 b88) b43 b27 (neg2 b22) b41 (neg2 b36) b5 b70 b4
  have b78 : ¬ v 78 := u4x3 h.g30.c4947 (neg2 b63) b43 b29
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b71 : v 71 := u4x1 h.g34.c6437 b4 b78 (neg2 b88)
  have b68 : v 68 := u5x4 h.g24.c4126 (neg2 b71) b43 (neg2 b56) (neg2 b63)
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b55 : v 55 := u4x2 h.g17.c3284 (neg2 b83) b34 (neg2 b68)
  have b77 : ¬ v 77 := u4x1 h.g45.c8069 b7 (neg2 b84) (neg2 b91)
  have b89 : v 89 := u5x4 h.g44.c7834 (neg2 b55) b41 b34 (neg2 b83)
  exact u5x5 h.g40.c7385 (neg2 b64) b5 b77 (neg2 b82) (neg2 b89)

theorem d10155 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ v 90 ∨ ¬ v 29 ∨ v 5 ∨ v 41 ∨ ¬ v 36 ∨ v 7 ∨ ¬ v 62 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b76 : v 76 := u5x0 (d10150 v h) (neg2 b35) (neg2 b32) b90 (neg2 b62)
  exact u4x4 h.g21.c3789 (neg2 b76) b41 b40 b42

theorem d10156 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 22 ∨ ¬ v 29 ∨ v 5 ∨ v 41 ∨ ¬ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x0 h.g14.c2848 b22 b56 (neg2 b60) b70
  have b78 : v 78 := u10x0 (d10155 v h) b85 b90 (neg2 b29) b5 b41 (neg2 b36) b7 (neg2 b62) b4
  have b71 : ¬ v 71 := u4x1 h.g27.c4560 b22 (neg2 b78) b43
  have b74 : v 74 := u4x1 h.g27.c4551 b22 (neg2 b78) b43
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b39 : v 39 := u4x2 h.g34.c6442 b4 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b61 : v 61 := u5x3 h.g5.c624 (neg2 b74) b4 b5 b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u4x4 h.g16.c3138 b32 b33 (neg2 b61) b35

theorem d10157 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 85 ∨ ¬ v 56 ∨ v 22 ∨ v 5 ∨ v 43 ∨ v 7 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b81 : v 81 := u4x2 h.g27.c4557 b22 (neg2 b71) b43
  have b46 : v 46 := u4x1 h.g36.c6684 (neg2 b56) b75 (neg2 b81)
  exact u4x4 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35) (neg2 b49)

theorem d10158 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 56 ∨ v 22 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 36 ∨ v 43 ∨ v 7 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b78 : v 78 := u8x0 (d10157 v h) b85 (neg2 b56) b22 b5 b43 b7 b4
  have b71 : ¬ v 71 := u4x1 h.g27.c4560 b22 (neg2 b78) b43
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b47 : v 47 := u8x0 (d10071 v h) b71 (neg2 b29) b43 b84 b57 (neg2 b36) b5
  exact u4x4 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42) (neg2 b49)

theorem d10159 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 78 ∨ ¬ v 26 ∨ ¬ v 49 ∨ v 22 ∨ ¬ v 29 ∨ v 57 ∨ v 5 ∨ ¬ v 48 ∨ ¬ v 36 ∨ v 43 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b50 : v 50 := u4x1 h.g12.c2388 b22 b57 b28
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b81 : v 81 := u4x2 h.g27.c4557 b22 (neg2 b71) b43
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b89 : v 89 := u5x4 h.g35.c6520 (neg2 b50) b4 b75 (neg2 b81)
  exact u4x4 h.g22.c3946 (neg2 b89) b40 (neg2 b62) b70

theorem d10160 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 22 ∨ ¬ v 29 ∨ v 34 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ ¬ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b56 : v 56 := u11x0 (d10156 v h) b22 (neg2 b29) b5 b41 (neg2 b36) b43 b7 (neg2 b62) b70 b4
  have b85 : v 85 := u9x0 (d10158 v h) (neg2 b56) b22 (neg2 b29) b5 (neg2 b36) b43 b7 b4
  have b26 : v 26 := u5x2 h.g14.c2866 (neg2 b85) b22 (neg2 b60) b70
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b27 : ¬ v 27 := u14x0 (d10159 v h) b78 (neg2 b26) (neg2 b49) b22 (neg2 b29) b57 b5 (neg2 b48) (neg2 b36) b43 (neg2 b62) b70 b4
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b71 : v 71 := u4x1 h.g34.c6437 b4 b78 (neg2 b88)
  have b81 : ¬ v 81 := u11x2 (d10147 v h) (neg2 b88) (neg2 b56) b78 b34 b5 b41 b43 b7 b70 b4
  exact u4x4 h.g27.c4557 b22 (neg2 b71) b81 b43

theorem d10161 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 78 ∨ ¬ v 26 ∨ ¬ v 49 ∨ v 22 ∨ ¬ v 29 ∨ v 57 ∨ ¬ v 60 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ ¬ v 36 ∨ v 43 ∨ ¬ v 62 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b76 : v 76 := u5x2 h.g29.c4848 (neg2 b60) b22 (neg2 b78) b43
  have b71 : ¬ v 71 := u4x1 h.g27.c4560 b22 (neg2 b78) b43
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g3.c376 (neg2 b26) (neg2 b27) (neg2 b48)
  have b55 : v 55 := u5x2 h.g13.c2661 (neg2 b78) b22 (neg2 b60) b28
  have b84 : v 84 := u8x4 (d10071 v h) b47 b71 (neg2 b29) b43 b57 (neg2 b36) b5
  have b42 : v 42 := u5x4 h.g21.c3777 (neg2 b76) b41 (neg2 b55) (neg2 b62)
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b35 : v 35 := u5x2 h.g48.c8455 (neg2 b60) b28 (neg2 b84) b90
  exact u4x4 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35) (neg2 b42)

theorem d10162 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 29 ∨ v 34 ∨ v 5 ∨ ¬ v 48 ∨ v 41 ∨ ¬ v 36 ∨ v 43 ∨ v 7 ∨ ¬ v 62 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b56 : v 56 := u11x0 (d10156 v h) b22 (neg2 b29) b5 b41 (neg2 b36) b43 b7 (neg2 b62) b70 b4
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b64 : v 64 := u4x3 h.g23.c4015 b43 (neg2 b56) b57
  have b85 : v 85 := u9x0 (d10158 v h) (neg2 b56) b22 (neg2 b29) b5 (neg2 b36) b43 b7 b4
  have b26 : v 26 := u5x2 h.g14.c2866 (neg2 b85) b22 (neg2 b60) b70
  have b78 : v 78 := u13x0 (d10160 v h) b22 (neg2 b29) b34 b5 (neg2 b48) b41 (neg2 b36) b43 b7 (neg2 b62) b70 b4
  have b71 : ¬ v 71 := u4x1 h.g27.c4560 b22 (neg2 b78) b43
  have b74 : v 74 := u4x1 h.g27.c4551 b22 (neg2 b78) b43
  have b27 : ¬ v 27 := u15x0 (d10161 v h) (neg2 b78) (neg2 b26) (neg2 b49) b22 (neg2 b29) b57 (neg2 b60) b5 (neg2 b48) b41 (neg2 b36) b43 (neg2 b62) b70
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b84 : v 84 := u5x3 h.g37.c6905 (neg2 b64) b4 (neg2 b74) (neg2 b88)
  have b69 : v 69 := u5x4 h.g25.c4315 (neg2 b78) b43 (neg2 b56) (neg2 b63)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  exact u4x4 h.g45.c8026 (neg2 b69) b41 b34 b91

theorem d10163 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 90 ∨ ¬ v 88 ∨ ¬ v 29 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ v 43 ∨ v 70 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : v 71 := u4x1 h.g34.c6437 b4 b78 (neg2 b88)
  have b32 : v 32 := u4x1 h.g35.c6455 b4 b78 (neg2 b88)
  have b83 : v 83 := u5x3 h.g30.c4933 (neg2 b63) b43 (neg2 b71) b90
  have b68 : v 68 := u5x4 h.g24.c4126 (neg2 b71) b43 (neg2 b56) (neg2 b63)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b55 : v 55 := u4x2 h.g17.c3284 (neg2 b83) b34 (neg2 b68)
  exact u5x5 h.g22.c3913 (neg2 b88) b39 (neg2 b55) b41 b70

theorem d10164 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 63 ∨ v 4 ∨ v 90 ∨ ¬ v 88 ∨ ¬ v 29 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u12x0 (d10163 v h) (neg2 b56) (neg2 b63) b90 (neg2 b88) (neg2 b29) b34 b41 (neg2 b36) b43 b70 b4
  have b71 : ¬ v 71 := u4x2 h.g28.c4749 (neg2 b56) b43 (neg2 b78)
  have b76 : v 76 := u4x2 h.g30.c4929 (neg2 b63) b43 (neg2 b78)
  have b69 : v 69 := u5x4 h.g25.c4315 (neg2 b78) b43 (neg2 b56) (neg2 b63)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b54 : v 54 := u4x2 h.g21.c3770 (neg2 b76) b41 (neg2 b69)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  exact u5x5 h.g18.c3427 (neg2 b88) b32 (neg2 b54) b34 b70

theorem d10165 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b5 : ¬ v 5 := u5x0 (d10142 v h) (neg2 b48) b7 b70 (neg2 b1)
  have b34 : ¬ v 34 := u5x0 (d10146 v h) (neg2 b48) b7 b70 (neg2 b1)
  have b29 : v 29 := u5x0 (d10154 v h) (neg2 b48) b7 b70 (neg2 b1)
  have b22 : v 22 := u12x0 (d10162 v h) (neg2 b29) b34 b5 (neg2 b48) b41 (neg2 b36) b43 b7 (neg2 b62) b70 b4
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b90 : ¬ v 90 := u4x3 h.g43.c7676 b27 b34 b41
  have b63 : v 63 := u5x3 h.g8.c1000 (neg2 b88) b4 b5 b70
  have b56 : v 56 := u7x1 (d10075 v h) (neg2 b88) b27 (neg2 b22) b41 (neg2 b36) b70
  exact u11x11 (d10164 v h) (neg2 b56) (neg2 b63) b4 b90 (neg2 b88) (neg2 b29) b34 b41 (neg2 b36) b43 b70

theorem d10166 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 56 ∨ ¬ v 60 ∨ v 5 ∨ v 29 ∨ v 48 ∨ v 41 ∨ v 43 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : ¬ v 78 := u5x3 h.g29.c4866 (neg2 b60) b22 b29 b43
  have b83 : v 83 := u5x3 h.g29.c4863 (neg2 b60) b22 b29 b43
  have b85 : ¬ v 85 := u5x0 h.g14.c2848 b22 b56 (neg2 b60) b70
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b69 : ¬ v 69 := u5x0 h.g45.c8007 b41 b77 (neg2 b83) b48
  exact u4x4 h.g26.c4444 (neg2 b83) b48 b55 b69

theorem d10167 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 5 ∨ v 29 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b48 : ¬ v 48 := u4x0 (d10165 v h) b7 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b22 : v 22 := u10x0 (d10166 v h) b56 (neg2 b60) b5 b29 b48 b41 b43 b7 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b76 : ¬ v 76 := u4x1 h.g43.c7668 b27 b41 b48
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b40 : v 40 := u4x1 h.g40.c7333 (neg2 b62) b76 b90
  have b42 : v 42 := u4x1 h.g48.c8494 (neg2 b62) b76 b90
  have b25 : ¬ v 25 := u4x2 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b39)
  have b26 : ¬ v 26 := u4x2 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b40)
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  exact u4x4 (d9538 v h) b27 b28 b26 b25

theorem d10168 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 29 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : ¬ v 48 := u4x0 (d10165 v h) b7 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b56 : v 56 := u6x0 (d10167 v h) b5 b29 b7 b70 (neg2 b1)
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b49 : v 49 := u4x3 h.g23.c4017 b43 (neg2 b56) b57
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g29.c4758 (neg2 b56) b43 b29
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b85 : v 85 := u4x3 h.g38.c7096 b5 (neg2 b75) (neg2 b82)
  have b47 : v 47 := u4x3 h.g38.c7098 b5 (neg2 b75) (neg2 b82)
  have b91 : v 91 := u5x4 h.g40.c7393 (neg2 b64) b5 (neg2 b75) (neg2 b82)
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b35 : v 35 := u4x1 h.g46.c8075 b7 b78 (neg2 b91)
  have b33 : v 33 := u5x2 h.g18.c3352 (neg2 b85) b29 (neg2 b61) b70
  exact u4x4 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35) (neg2 b49)

theorem d10169 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u4x0 (d10165 v h) b7 b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b33 : v 33 := u4x2 h.g40.c7351 (neg2 b62) b40 b90
  have b68 : v 68 := u5x4 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62)
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  exact u5x5 h.g45.c7992 (neg2 b68) b34 (neg2 b76) b41 b48

theorem d10170 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x0 (d10127 v h) b7 b70 (neg2 b1)
  have b36 : v 36 := u4x0 (d10141 v h) b7 b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b48 : ¬ v 48 := u4x0 (d10165 v h) b7 b70 (neg2 b1)
  have b5 : ¬ v 5 := u4x0 (d10169 v h) b7 b70 (neg2 b1)
  have b29 : v 29 := u5x1 (d10168 v h) b5 b7 b70 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  exact u11x11 (d10156 v h) b56 b22 (neg2 b29) b5 b41 (neg2 b36) b43 b7 (neg2 b62) b70 b4

theorem d10171 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 36 ∨ v 29 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b35 : v 35 := u4x2 h.g49.c8514 (neg2 b62) b42 b49
  have b40 : v 40 := u4x2 h.g21.c3789 (neg2 b76) b41 b42
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b5 : ¬ v 5 := u4x2 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b40)
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b89 : v 89 := u5x4 h.g43.c7801 (neg2 b54) b34 (neg2 b76) b41
  exact u5x5 h.g40.c7385 (neg2 b64) b5 b77 (neg2 b82) (neg2 b89)

theorem d10172 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 48 ∨ v 42 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  exact u4x4 h.g43.c7812 (neg2 b54) b34 b41 b48

theorem d10173 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 29 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b41 : ¬ v 41 := u4x3 h.g0.c89 (neg2 b1) (neg2 b36) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7)
  have b48 : ¬ v 48 := u5x0 (d10171 v h) (neg2 b36) b29 b70 (neg2 b1)
  have b90 : v 90 := u7x0 (d10172 v h) b48 b42 b41 (neg2 b7) (neg2 b62) (neg2 b6)
  have b40 : v 40 := u4x2 h.g22.c3976 (neg2 b90) b41 b70
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b76 : ¬ v 76 := u5x2 h.g44.c7856 (neg2 b56) b48 b41 (neg2 b90)
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b91 : ¬ v 91 := u4x3 h.g48.c8495 (neg2 b62) b42 b76
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b43 : ¬ v 43 := u4x1 h.g1.c111 (neg2 b1) (neg2 b7) (neg2 b49)
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b5 : v 5 := u5x1 h.g40.c7393 (neg2 b64) (neg2 b75) (neg2 b82) b91
  exact u4x4 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5) (neg2 b40)

theorem d10174 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x0 (d10173 v h) b29 b70 (neg2 b1)
  have b43 : v 43 := u4x3 h.g30.c4923 (neg2 b62) b36 b29
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b85 : ¬ v 85 := u4x3 h.g30.c4922 (neg2 b62) b36 b29
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b34 : v 34 := u4x2 h.g44.c7866 (neg2 b56) b48 b41
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b5 : ¬ v 5 := u4x2 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b47)
  exact u4x4 h.g38.c7096 b5 (neg2 b75) (neg2 b82) b85

theorem d10175 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x0 (d10173 v h) b29 b70 (neg2 b1)
  have b43 : v 43 := u4x3 h.g30.c4923 (neg2 b62) b36 b29
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b48 : ¬ v 48 := u4x3 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b6)
  have b49 : ¬ v 49 := u4x3 h.g1.c111 (neg2 b1) (neg2 b43) (neg2 b7)
  have b41 : v 41 := u4x0 (d10174 v h) b29 b70 (neg2 b1)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b35 : v 35 := u4x2 h.g49.c8514 (neg2 b62) b42 b49
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  exact u4x4 h.g18.c3472 (neg2 b90) b34 b56 b70

theorem d10176 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 48 ∨ v 41 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b29 : v 29 := u3x0 (d10175 v h) b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b42 : v 42 := u4x1 h.g49.c8514 (neg2 b62) b35 b49
  have b36 : ¬ v 36 := u4x1 h.g0.c90 (neg2 b1) (neg2 b7) (neg2 b42)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b71 : ¬ v 71 := u4x2 h.g30.c4914 (neg2 b62) b36 b43
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b85 : ¬ v 85 := u5x0 h.g21.c3820 b36 b56 (neg2 b62) b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3499 b35 b56 b34 b70
  have b78 : v 78 := u4x2 h.g34.c6436 b4 b71 b85
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b55 : ¬ v 55 := u5x2 h.g21.c3775 (neg2 b76) b41 (neg2 b62) b68
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u4x1 h.g0.c48 (neg2 b1) (neg2 b7) (neg2 b28)
  exact u5x5 h.g13.c2662 (neg2 b78) b22 b55 b27 b69

theorem d10177 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 41 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b29 : v 29 := u3x0 (d10175 v h) b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b42 : v 42 := u4x1 h.g49.c8514 (neg2 b62) b35 b49
  have b36 : ¬ v 36 := u4x1 h.g0.c90 (neg2 b1) (neg2 b7) (neg2 b42)
  have b56 : v 56 := u5x0 (d10176 v h) (neg2 b48) b41 b70 (neg2 b1)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b57 : v 57 := u4x2 h.g23.c4017 b43 (neg2 b56) b49
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b5 : ¬ v 5 := u4x2 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b33)
  have b90 : v 90 := u5x4 h.g39.c7204 (neg2 b57) b5 (neg2 b75) (neg2 b82)
  have b68 : v 68 := u4x3 h.g5.c652 (neg2 b75) b5 (neg2 b57)
  exact u4x4 h.g45.c8000 (neg2 b68) b34 b41 (neg2 b90)

theorem d10178 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b29 : v 29 := u3x0 (d10175 v h) b70 (neg2 b1)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b48 : ¬ v 48 := u4x0 (d10177 v h) b41 b70 (neg2 b1)
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b76 : ¬ v 76 := u5x0 h.g21.c3766 b41 b54 (neg2 b62) b68
  have b42 : v 42 := u4x1 h.g49.c8512 (neg2 b62) b35 b90
  have b36 : v 36 := u4x1 h.g29.c4903 (neg2 b62) b76 b90
  exact u4x4 h.g0.c90 (neg2 b1) (neg2 b36) (neg2 b7) (neg2 b42)

theorem d10179 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b6 : v 6 := u3x0 (d10005 v h) b70 (neg2 b1)
  have b62 : v 62 := u3x0 (d10090 v h) b70 (neg2 b1)
  have b7 : v 7 := u3x0 (d10170 v h) b70 (neg2 b1)
  have b29 : v 29 := u3x0 (d10175 v h) b70 (neg2 b1)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g0.c69 (neg2 b1) (neg2 b29) (neg2 b7)
  have b41 : v 41 := u3x0 (d10178 v h) b70 (neg2 b1)
  have b36 : ¬ v 36 := u4x1 h.g0.c89 (neg2 b1) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b49 : v 49 := u4x3 h.g49.c8514 (neg2 b62) b42 b35
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g1.c111 (neg2 b1) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7994 b34 b84 (neg2 b90)
  have b76 : v 76 := u5x2 h.g29.c4899 (neg2 b62) b36 b83 b43
  exact u4x4 h.g25.c4264 (neg2 b76) b48 (neg2 b56) b68

theorem d10180 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b55 : ¬ v 55 := u4x0 h.g44.c7828 b41 (neg2 b76) b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  exact u4x4 h.g21.c3770 (neg2 b76) b41 b54 (neg2 b69)

theorem d10181 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 83 ∨ ¬ v 50 ∨ v 5 ∨ v 34 ∨ v 29 ∨ v 43 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b75 : ¬ v 75 := u4x1 h.g38.c7094 b5 b78 (neg2 b89)
  have b54 : v 54 := u5x2 h.g24.c4118 (neg2 b71) b43 (neg2 b63) (neg2 b70)
  have b91 : ¬ v 91 := u5x4 h.g46.c8168 (neg2 b50) b7 b75 (neg2 b84)
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  exact u4x4 h.g45.c8026 (neg2 b69) b41 b34 b91

theorem d10182 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 90 ∨ v 5 ∨ v 34 ∨ ¬ v 62 ∨ v 29 ∨ v 43 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b83 : v 83 := u5x3 h.g29.c4863 (neg2 b60) b22 b29 b43
  have b89 : ¬ v 89 := u10x0 (d10181 v h) (neg2 b83) (neg2 b50) b5 b34 b29 b43 b41 b7 (neg2 b70)
  have b35 : v 35 := u5x2 h.g47.c8185 (neg2 b50) b7 (neg2 b84) b89
  have b32 : v 32 := u5x2 h.g35.c6538 (neg2 b50) b4 (neg2 b81) b89
  have b76 : ¬ v 76 := u5x1 (d10180 v h) b89 (neg2 b83) b34 b41
  exact u5x5 (d10150 v h) b76 (neg2 b35) (neg2 b32) b90 (neg2 b62)

theorem d10183 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 5 ∨ v 34 ∨ v 29 ∨ v 43 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b63 : v 63 := u5x3 h.g8.c1002 (neg2 b88) b4 b5 b7
  have b71 : v 71 := u4x1 h.g34.c6437 b4 b78 (neg2 b88)
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b54 : v 54 := u5x2 h.g24.c4118 (neg2 b71) b43 (neg2 b63) (neg2 b70)
  have b89 : ¬ v 89 := u10x0 (d10181 v h) (neg2 b83) (neg2 b50) b5 b34 b29 b43 b41 b7 (neg2 b70)
  exact u4x4 h.g43.c7810 (neg2 b54) b34 b41 b89

theorem d10184 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 90 ∨ v 34 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b55 : ¬ v 55 := u5x0 h.g44.c7835 b41 b34 (neg2 b83) (neg2 b90)
  have b69 : ¬ v 69 := u5x0 h.g45.c8024 b41 b34 (neg2 b83) (neg2 b90)
  exact u4x4 h.g17.c3283 (neg2 b83) b34 b55 b69

theorem d10185 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 34 ∨ ¬ v 62 ∨ v 29 ∨ v 43 ∨ ¬ v 6 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b88 : ¬ v 88 := u8x0 (d10183 v h) b5 b34 b29 b43 b41 b7 (neg2 b1)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : ¬ v 22 := u4x1 h.g0.c47 (neg2 b1) (neg2 b6) (neg2 b27)
  have b83 : v 83 := u5x3 h.g29.c4863 (neg2 b60) b22 b29 b43
  have b90 : v 90 := u10x1 (d10182 v h) b22 b5 b34 (neg2 b62) b29 b43 b41 b7 (neg2 b1)
  exact u4x4 (d10184 v h) (neg2 b83) (neg2 b90) b34 b41

theorem d10186 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 62 ∨ v 29 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b5 : v 5 := u9x0 (d10185 v h) b34 (neg2 b62) b29 b43 (neg2 b6) b41 b7 (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b90 : v 90 := u5x4 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  have b68 : ¬ v 68 := u5x0 h.g45.c7991 b34 (neg2 b76) b41 (neg2 b90)
  exact u5x5 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62) b68

theorem d10187 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 34 ∨ v 29 ∨ v 43 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b77 : ¬ v 77 := u5x2 h.g47.c8176 (neg2 b50) b7 (neg2 b84) b89
  have b75 : v 75 := u5x2 h.g46.c8167 (neg2 b50) b7 (neg2 b84) b89
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b26 : v 26 := u4x1 h.g13.c2596 (neg2 b75) (neg2 b60) b68
  have b40 : v 40 := u4x1 h.g21.c3760 (neg2 b75) b41 b68
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b54 : v 54 := u5x2 h.g12.c2473 (neg2 b71) b22 b27 b68
  have b81 : v 81 := u4x2 h.g27.c4566 b22 b29 b43
  have b32 : v 32 := u4x1 h.g36.c6646 (neg2 b54) (neg2 b81) b89
  have b46 : v 46 := u4x1 h.g38.c7062 (neg2 b70) b77 (neg2 b81)
  exact u4x4 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34) (neg2 b48)

theorem d10188 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 29 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b5 : v 5 := u9x0 (d10187 v h) (neg2 b34) b29 b43 (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  exact u4x4 h.g42.c7569 (neg2 b70) b47 b33 b40

theorem d10189 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b34 : ¬ v 34 := u8x0 (d10188 v h) b29 (neg2 b6) (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b62 : ¬ v 62 := u9x1 (d10186 v h) b34 b29 (neg2 b6) (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b90 : ¬ v 90 := u4x3 h.g44.c7838 (neg2 b55) b41 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3778 b41 (neg2 b55) b68
  exact u5x5 h.g48.c8356 (neg2 b57) b7 b76 (neg2 b84) b90

theorem d10190 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 78 ∨ ¬ v 76 ∨ ¬ v 62 ∨ v 5 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : v 40 := u4x2 h.g21.c3789 (neg2 b76) b41 b42
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  exact u4x4 h.g38.c7103 b5 b33 b78 (neg2 b89)

theorem d10191 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 47 ∨ v 5 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : v 42 := u9x0 (d10190 v h) b78 (neg2 b76) (neg2 b62) b5 b34 (neg2 b29) (neg2 b36) b41
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  exact u5x5 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62) b68

theorem d10192 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 90 ∨ v 22 ∨ ¬ v 62 ∨ ¬ v 47 ∨ v 56 ∨ v 5 ∨ v 34 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : v 78 := u10x0 (d10191 v h) (neg2 b76) (neg2 b62) (neg2 b47) b5 b34 (neg2 b29) (neg2 b36) b41 b7
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b74 : v 74 := u4x1 h.g27.c4551 b22 (neg2 b78) b43
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b42 : v 42 := u4x1 h.g48.c8503 (neg2 b62) (neg2 b77) b90
  have b39 : v 39 := u4x1 h.g37.c6856 (neg2 b62) (neg2 b74) b90
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b84 : ¬ v 84 := u5x3 h.g48.c8473 (neg2 b61) b35 (neg2 b77) b90
  have b54 : ¬ v 54 := u5x3 (d9221 v h) b35 (neg2 b61) b90 b34
  have b68 : ¬ v 68 := u5x0 h.g37.c7012 b32 (neg2 b74) b84 b91
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d10193 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 22 ∨ ¬ v 62 ∨ ¬ v 47 ∨ v 56 ∨ ¬ v 60 ∨ v 5 ∨ v 34 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b76 : ¬ v 76 := u14x0 (d10192 v h) b90 b22 (neg2 b62) (neg2 b47) b56 b5 b34 (neg2 b29) b43 (neg2 b36) b41 b7 (neg2 b70)
  have b40 : v 40 := u4x1 h.g40.c7333 (neg2 b62) b76 b90
  have b42 : v 42 := u4x1 h.g48.c8494 (neg2 b62) b76 b90
  have b83 : v 83 := u5x3 h.g29.c4845 (neg2 b60) b22 b76 b43
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u4x4 h.g17.c3303 (neg2 b83) b34 b33 b35

theorem d10194 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 56 ∨ v 34 ∨ ¬ v 29 ∨ ¬ v 36 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u4x3 h.g18.c3474 (neg2 b90) b34 b56
  have b42 : v 42 := u4x3 h.g22.c3960 (neg2 b90) b41 b56
  exact u4x4 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35) (neg2 b42)

theorem d10195 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 88 ∨ ¬ v 62 ∨ v 5 ∨ v 34 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b63 : v 63 := u5x3 h.g8.c1002 (neg2 b88) b4 b5 b7
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b78 : v 78 := u10x0 (d10191 v h) (neg2 b76) (neg2 b62) (neg2 b47) b5 b34 (neg2 b29) (neg2 b36) b41 b7
  have b71 : ¬ v 71 := u4x2 h.g31.c5127 (neg2 b70) b43 (neg2 b78)
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b55 : v 55 := u5x2 h.g25.c4307 (neg2 b78) b43 (neg2 b63) (neg2 b70)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  exact u5x5 h.g18.c3416 (neg2 b88) b32 b56 (neg2 b61) (neg2 b68)

theorem d10196 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 5 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b90 : ¬ v 90 := u6x0 (d10194 v h) b56 b34 (neg2 b29) (neg2 b36) b41
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b60 : v 60 := u4x2 h.g4.c516 b4 b5 b7
  have b22 : v 22 := u14x1 (d10193 v h) b90 (neg2 b62) (neg2 b47) b56 (neg2 b60) b5 b34 (neg2 b29) b43 (neg2 b36) b41 b7 (neg2 b70)
  have b27 : ¬ v 27 := u4x3 h.g0.c47 (neg2 b1) (neg2 b22) (neg2 b6)
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b63 : v 63 := u5x3 h.g8.c1002 (neg2 b88) b4 b5 b7
  have b76 : ¬ v 76 := u11x0 (d10195 v h) (neg2 b88) (neg2 b62) b5 b34 (neg2 b29) b43 (neg2 b36) b41 b7 (neg2 b1)
  have b40 : v 40 := u4x1 h.g40.c7333 (neg2 b62) b76 b90
  have b42 : v 42 := u4x1 h.g48.c8494 (neg2 b62) b76 b90
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u4x4 h.g17.c3303 (neg2 b83) b34 b33 b35

theorem d10197 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 29 ∨ v 43 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b62 : ¬ v 62 := u9x0 (d10196 v h) b5 (neg2 b29) b43 (neg2 b6) (neg2 b36) b41 b7 (neg2 b1)
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b91 : ¬ v 91 := u5x4 h.g47.c8174 (neg2 b50) b7 (neg2 b77) b82
  have b89 : v 89 := u5x4 h.g46.c8173 (neg2 b50) b7 (neg2 b77) b82
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b78 : v 78 := u4x2 h.g38.c7085 b5 b71 (neg2 b89)
  have b55 : v 55 := u5x2 h.g25.c4303 (neg2 b78) b43 b62 b69
  have b76 : v 76 := u4x2 h.g30.c4929 (neg2 b63) b43 (neg2 b78)
  exact u4x4 h.g21.c3778 (neg2 b76) b41 (neg2 b55) b68

theorem d10198 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u7x0 (d10189 v h) (neg2 b6) (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b5 : v 5 := u8x0 (d10197 v h) (neg2 b29) b43 (neg2 b6) (neg2 b36) b41 b7 (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  exact u4x4 h.g42.c7569 (neg2 b70) b47 b33 b40

theorem d10199 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 84 ∨ ¬ v 57 ∨ v 29 ∨ v 40 ∨ v 50 ∨ v 6 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b76 : v 76 := u5x2 h.g48.c8356 (neg2 b57) b7 (neg2 b84) b90
  exact u4x4 h.g21.c3787 (neg2 b76) b41 b40 b68

theorem d10202 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 55 ∨ v 63 ∨ v 29 ∨ v 6 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b85 : v 85 := u4x3 h.g42.c7585 b6 (neg2 b76) b41
  have b68 : v 68 := u4x3 h.g21.c3778 (neg2 b76) b41 (neg2 b55)
  exact u5x5 h.g17.c3341 (neg2 b85) b29 (neg2 b54) b63 (neg2 b68)

theorem d10203 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 29 ∨ v 40 ∨ v 50 ∨ v 6 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  have b34 : v 34 := u9x0 (d10199 v h) (neg2 b84) (neg2 b57) b29 b40 b50 b6 b41 b7
  have b76 : ¬ v 76 := u7x0 (d10202 v h) (neg2 b55) b63 b29 b6 b41 b7
  have b49 : v 49 := u5x4 h.g48.c8358 (neg2 b57) b7 b76 (neg2 b84)
  have b90 : v 90 := u5x4 h.g48.c8356 (neg2 b57) b7 b76 (neg2 b84)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b71 : v 71 := u4x1 h.g42.c7571 b6 b78 (neg2 b90)
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  exact u5x5 h.g24.c4124 (neg2 b71) b43 (neg2 b56) b61 (neg2 b70)

theorem d10204 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d10198 v h) (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : v 43 := u9x0 (d10203 v h) b29 b40 b50 b6 (neg2 b48) b41 b7 (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b42 : v 42 := u4x1 h.g21.c3816 (neg2 b77) b40 b41
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b89 : v 89 := u5x4 h.g28.c4684 (neg2 b54) b29 b75 (neg2 b78)
  have b69 : v 69 := u5x4 h.g16.c3154 (neg2 b78) b29 (neg2 b54) (neg2 b61)
  exact u4x4 h.g22.c3944 (neg2 b89) b40 b63 (neg2 b69)

theorem d10207 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 33 ∨ ¬ v 29 ∨ v 40 ∨ v 6 ∨ ¬ v 36 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b90 : ¬ v 90 := u4x3 h.g42.c7586 b6 (neg2 b76) b41
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b42 : v 42 := u4x3 h.g21.c3789 (neg2 b76) b41 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b82 : ¬ v 82 := u4x0 h.g17.c3269 b33 b62 (neg2 b68)
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u4x4 h.g47.c8291 (neg2 b54) b35 b82 (neg2 b91)

theorem d10208 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 43 ∨ v 33 ∨ ¬ v 29 ∨ v 40 ∨ v 6 ∨ ¬ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b89 : ¬ v 89 := u4x3 h.g40.c7352 (neg2 b62) b40 b33
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b42 : v 42 := u4x3 h.g22.c3978 (neg2 b90) b41 b40
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b82 : v 82 := u5x3 h.g28.c4744 (neg2 b56) b43 (neg2 b71) b89
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b61 : v 61 := u5x3 h.g24.c4124 (neg2 b71) b43 (neg2 b56) (neg2 b70)
  exact u4x4 h.g17.c3273 (neg2 b82) b33 (neg2 b61) b35

theorem d10209 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 62 ∨ v 76 ∨ ¬ v 57 ∨ v 63 ∨ v 43 ∨ v 33 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 36 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : ¬ v 84 := u5x3 h.g48.c8356 (neg2 b57) b7 b76 b90
  have b42 : v 42 := u5x3 h.g48.c8359 (neg2 b57) b7 b76 b90
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b82 : ¬ v 82 := u5x0 h.g17.c3261 b33 (neg2 b54) b62 b35
  have b89 : ¬ v 89 := u5x0 h.g18.c3450 b33 (neg2 b54) b63 b35
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d10210 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u6x0 (d10198 v h) (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b40 : ¬ v 40 := u4x3 h.g0.c88 (neg2 b1) (neg2 b36) (neg2 b5)
  have b29 : v 29 := u6x0 (d10204 v h) (neg2 b36) (neg2 b48) b41 b7 (neg2 b1)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b43 : ¬ v 43 := u4x1 h.g1.c109 (neg2 b1) (neg2 b5) (neg2 b47)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b76 : ¬ v 76 := u8x0 (d10207 v h) b33 (neg2 b29) b40 b6 (neg2 b36) b41 b7
  have b62 : ¬ v 62 := u10x0 (d10208 v h) b43 b33 (neg2 b29) b40 b6 (neg2 b36) b41 b7 (neg2 b70)
  have b90 : v 90 := u12x0 (d10209 v h) b62 b76 (neg2 b57) b63 b43 b33 (neg2 b29) b6 (neg2 b36) b7 (neg2 b70)
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  exact u4x4 h.g28.c4746 (neg2 b56) b43 (neg2 b71) b82

theorem d10211 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 85 ∨ v 47 ∨ v 50 ∨ ¬ v 53 ∨ v 6 ∨ v 29 ∨ v 36 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b77 : v 77 := u8x0 (d9812 v h) (neg2 b62) b85 b36 b29 b50 b7 b6
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b61 : ¬ v 61 := u5x3 h.g16.c3154 (neg2 b78) b29 (neg2 b54) b69
  have b27 : v 27 := u5x1 h.g43.c7766 (neg2 b53) b75 b41 (neg2 b90)
  have b49 : v 49 := u5x1 h.g25.c4295 (neg2 b77) b47 b61 (neg2 b70)
  have b28 : v 28 := u4x1 h.g13.c2640 (neg2 b77) (neg2 b53) b61
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d10212 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 62 ∨ v 85 ∨ v 69 ∨ v 6 ∨ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  exact u5x5 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b62 b69

theorem d10213 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 55 ∨ ¬ v 84 ∨ ¬ v 71 ∨ v 76 ∨ v 50 ∨ v 29 ∨ v 36 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b57 : ¬ v 57 := u5x0 h.g48.c8356 b7 b76 (neg2 b84) b90
  have b68 : v 68 := u5x4 h.g20.c3637 (neg2 b71) b36 (neg2 b55) b61
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d10214 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u5x0 (d10210 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b43 : v 43 := u4x1 h.g31.c5139 (neg2 b70) b29 b36
  have b6 : ¬ v 6 := u4x2 h.g1.c110 (neg2 b1) (neg2 b43) (neg2 b48)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b85 : ¬ v 85 := u7x0 (d9810 v h) b36 b29 b47 b7 b6 (neg2 b1)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b62 : ¬ v 62 := u12x0 (d10211 v h) b85 b47 b50 (neg2 b53) b6 b29 b36 (neg2 b48) b41 b7 (neg2 b70)
  have b77 : ¬ v 77 := u7x0 (d10212 v h) b62 b85 b69 b6 b29 b7
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b90 : v 90 := u9x0 (d10213 v h) (neg2 b55) (neg2 b84) (neg2 b71) b76 b50 b29 b36 b7
  exact u5x5 h.g44.c7874 (neg2 b64) b6 b77 b41 (neg2 b90)

theorem d10215 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 42 ∨ v 90 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 50 ∨ ¬ v 61 ∨ v 5 ∨ v 71 ∨ v 34 ∨ v 41 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b75 : ¬ v 75 := u4x2 h.g40.c7342 (neg2 b62) b40 b90
  have b83 : ¬ v 83 := u5x2 (d10180 v h) b89 (neg2 b76) b34 b41
  have b39 : v 39 := u5x3 h.g35.c6523 (neg2 b50) b4 b75 b89
  have b35 : v 35 := u4x1 h.g48.c8479 (neg2 b61) b83 b90
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  exact u4x4 h.g3.c396 (neg2 b32) (neg2 b39) (neg2 b35) (neg2 b42)

theorem d10216 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 76 ∨ ¬ v 62 ∨ ¬ v 47 ∨ ¬ v 50 ∨ v 5 ∨ v 71 ∨ ¬ v 77 ∨ v 34 ∨ v 41 ∨ v 7 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b42 : v 42 := u4x1 h.g48.c8503 (neg2 b62) (neg2 b77) b90
  have b40 : v 40 := u12x0 (d10215 v h) (neg2 b42) b90 (neg2 b76) (neg2 b62) (neg2 b50) (neg2 b61) b5 b71 b34 b41 b4
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b82 : v 82 := u5x3 h.g47.c8175 (neg2 b50) b7 (neg2 b77) b49
  have b89 : ¬ v 89 := u4x3 h.g38.c7088 b5 b71 (neg2 b82)
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  have b83 : ¬ v 83 := u5x2 (d10180 v h) b89 (neg2 b76) b34 b41
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  exact u4x4 h.g48.c8479 (neg2 b61) b35 b83 b90

theorem d10217 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 62 ∨ v 4 ∨ ¬ v 47 ∨ ¬ v 50 ∨ v 5 ∨ v 71 ∨ ¬ v 77 ∨ v 34 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : v 90 := u12x0 (d10216 v h) (neg2 b76) (neg2 b62) (neg2 b47) (neg2 b50) b5 b71 (neg2 b77) b34 b41 b7 b4
  have b54 : ¬ v 54 := u4x0 h.g43.c7811 b34 b41 (neg2 b90)
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d10218 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 47 ∨ ¬ v 50 ∨ v 5 ∨ v 71 ∨ ¬ v 77 ∨ v 34 ∨ v 43 ∨ v 36 ∨ v 41 ∨ v 7 ∨ v 4 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  exact u11x11 (d10217 v h) (neg2 b76) (neg2 b62) b4 (neg2 b47) (neg2 b50) b5 b71 (neg2 b77) b34 b41 b7

theorem d10219 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 34 ∨ v 43 ∨ v 36 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b57 : ¬ v 57 := u4x2 h.g4.c519 b4 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b62 : ¬ v 62 := u12x0 (d10218 v h) (neg2 b47) (neg2 b50) b5 b71 (neg2 b77) b34 b43 b36 b41 b7 b4
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b89 : v 89 := u5x4 h.g46.c8173 (neg2 b50) b7 (neg2 b77) b82
  have b91 : ¬ v 91 := u5x4 h.g47.c8174 (neg2 b50) b7 (neg2 b77) b82
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b78 : v 78 := u4x2 h.g38.c7085 b5 b71 (neg2 b89)
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b55 : v 55 := u5x2 h.g25.c4307 (neg2 b78) b43 (neg2 b63) (neg2 b70)
  exact u4x4 h.g21.c3778 (neg2 b76) b41 (neg2 b55) b68

theorem d10220 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u5x0 (d10214 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b36 : ¬ v 36 := u5x0 (d10210 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b43 : ¬ v 43 := u4x1 h.g1.c110 (neg2 b1) (neg2 b6) (neg2 b48)
  have b34 : ¬ v 34 := u4x3 h.g0.c68 (neg2 b1) (neg2 b29) (neg2 b6)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b5 : v 5 := u7x0 (d10219 v h) b34 b43 b36 b41 b7 (neg2 b1)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  have b90 : v 90 := u5x4 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  exact u4x4 h.g43.c7805 (neg2 b54) b34 b82 (neg2 b90)

theorem d10221 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u5x0 (d10210 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d10220 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b29 : v 29 := u5x0 (d10214 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b53 : v 53 := u4x1 h.g4.c504 b4 b6 b7
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b84 : ¬ v 84 := u5x3 h.g48.c8365 (neg2 b57) b7 (neg2 b77) b90
  have b83 : v 83 := u5x3 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b90
  have b47 : v 47 := u4x1 h.g42.c7563 (neg2 b70) b33 b84
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b34 : v 34 := u4x1 h.g17.c3301 (neg2 b83) b33 b69
  have b27 : v 27 := u4x1 h.g14.c2806 (neg2 b83) (neg2 b53) b69
  have b76 : ¬ v 76 := u5x3 (d9469 v h) b41 b84 b33 (neg2 b55)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g29.c4905 b36 b76 b43
  have b81 : ¬ v 81 := u5x3 h.g36.c6709 (neg2 b57) b4 b76 b90
  have b74 : v 74 := u4x1 h.g27.c4554 b22 b36 b43
  have b78 : ¬ v 78 := u5x0 h.g13.c2665 b22 (neg2 b53) b62 b69
  have b88 : v 88 := u4x3 h.g39.c7183 b26 b33 b81
  exact u4x4 h.g34.c6446 b4 (neg2 b74) b78 (neg2 b88)

theorem d10222 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 41 ∨ v 7 ∨ ¬ v 1 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u2x0 (d10179 v h) (neg2 b1)
  have b4 : ¬ v 4 := u2x0 (d9777 v h) (neg2 b1)
  have b36 : ¬ v 36 := u5x0 (d10210 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b29 : v 29 := u5x0 (d10214 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b6 : ¬ v 6 := u5x0 (d10220 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b5 : v 5 := u4x1 h.g4.c522 b4 b6 b7
  have b50 : ¬ v 50 := u4x1 h.g4.c513 b4 b6 b7
  have b33 : ¬ v 33 := u4x3 h.g0.c67 (neg2 b1) (neg2 b29) (neg2 b5)
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b43 : v 43 := u5x0 (d10221 v h) (neg2 b48) b41 b7 (neg2 b1)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g1.c109 (neg2 b1) (neg2 b43) (neg2 b5)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  exact u4x4 h.g28.c4715 (neg2 b55) b36 b75 (neg2 b85)

theorem d10223 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 29 ∨ v 76 ∨ ¬ v 77 ∨ v 48 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b47 : v 47 := u4x1 h.g23.c4031 b43 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 h.g23.c4022 b43 b48 (neg2 b70)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b85 : v 85 := u4x3 h.g45.c8068 b7 (neg2 b77) (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8070 b7 (neg2 b77) (neg2 b84)
  have b89 : v 89 := u5x4 h.g47.c8176 (neg2 b50) b7 (neg2 b77) (neg2 b84)
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b68 : ¬ v 68 := u5x4 h.g17.c3335 (neg2 b85) b29 b56 (neg2 b61)
  have b40 : v 40 := u4x1 h.g40.c7334 (neg2 b62) b76 (neg2 b89)
  have b55 : v 55 := u4x2 h.g26.c4445 (neg2 b83) b48 (neg2 b70)
  have b42 : v 42 := u5x1 h.g21.c3802 (neg2 b77) (neg2 b55) (neg2 b62) b68
  exact u4x4 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42) (neg2 b49)

theorem d10224 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 61 ∨ ¬ v 36 ∨ v 29 ∨ v 76 ∨ ¬ v 77 ∨ v 48 ∨ v 7 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u7x0 (d10223 v h) b29 b76 (neg2 b77) b48 b7 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b49 : v 49 := u4x1 h.g25.c4302 (neg2 b77) b47 b48
  have b85 : ¬ v 85 := u5x4 h.g29.c4871 (neg2 b61) b29 b76 b83
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  exact u4x4 h.g46.c8071 b7 (neg2 b77) b42 b85

end Cached8101.SevenCore
