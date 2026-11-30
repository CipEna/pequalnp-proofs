import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup06

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d10762 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 29 ∨ ¬ v 75 ∨ v 89 ∨ ¬ v 35 ∨ v 40 ∨ v 50 ∨ ¬ v 78 ∨ v 6 ∨ v 36 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u8x2 (d10729 v h) b47 b89 (neg2 b78) b6 b40 b36 b49
  have b12 : v 12 := u4x0 h.g38.c7128 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b8 : ¬ v 8 := u4x0 h.g1.c172 (neg2 b29) (neg2 b12) (neg2 b33)
  have b14 : ¬ v 14 := u4x2 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b13 : v 13 := u4x2 h.g8.c1098 b8 b50 b14
  have b27 : v 27 := u4x2 h.g12.c2394 b22 b50 b28
  exact u4x4 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b13) (neg2 b27)

theorem d10763 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 40 ∨ v 71 ∨ ¬ v 55 ∨ v 50 ∨ ¬ v 78 ∨ v 83 ∨ v 6 ∨ v 34 ∨ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : v 35 := u10x0 (d10731 v h) (neg2 b78) b83 b6 b40 b34 b36 (neg2 b43) b49 b70
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b29 : v 29 := u4x2 h.g28.c4732 (neg2 b55) b36 b89
  have b47 : v 47 := u11x0 (d10762 v h) (neg2 b29) (neg2 b75) b89 (neg2 b35) b40 b50 (neg2 b78) b6 b36 b49
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b68 : v 68 := u4x3 h.g21.c3754 (neg2 b75) b40 b61
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b30 : v 30 := u4x0 h.g15.c3086 b33 b34 (neg2 b68)
  have b38 : ¬ v 38 := u4x1 h.g3.c393 (neg2 b31) (neg2 b35) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b37 : ¬ v 37 := u4x1 h.g3.c389 (neg2 b30) (neg2 b35) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d10764 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10732 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10760 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b71 : ¬ v 71 := u10x0 (d10761 v h) (neg2 b78) b6 b7 b34 b36 (neg2 b42) (neg2 b43) b49 b70
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b50 : ¬ v 50 := u5x2 h.g6.c729 (neg2 b78) b1 b6 b7
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : v 35 := u10x0 (d10731 v h) (neg2 b78) b83 b6 b40 b34 b36 (neg2 b43) b49 b70
  have b89 : v 89 := u14x0 (d10763 v h) b40 b71 (neg2 b55) b50 (neg2 b78) b83 b6 b34 b36 (neg2 b42) (neg2 b43) b49 b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b63 : v 63 := u5x3 h.g22.c3934 (neg2 b89) b40 (neg2 b55) b70
  have b62 : ¬ v 62 := u4x2 h.g22.c3946 (neg2 b89) b40 b70
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b76 : v 76 := u4x2 h.g49.c8517 (neg2 b63) b49 b83
  have b77 : ¬ v 77 := u4x2 h.g49.c8526 (neg2 b63) b49 b83
  have b46 : v 46 := u4x1 h.g37.c6888 (neg2 b63) b32 b83
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b29 : v 29 := u5x1 h.g16.c3151 (neg2 b78) (neg2 b54) b62 b69
  have b81 : ¬ v 81 := u5x0 h.g16.c3232 b32 (neg2 b54) b62 b69
  have b68 : ¬ v 68 := u4x3 h.g16.c3131 b32 (neg2 b54) b34
  have b67 : v 67 := u4x3 h.g16.c3130 b32 (neg2 b54) b34
  have b88 : ¬ v 88 := u5x0 h.g18.c3427 b32 (neg2 b54) b34 b70
  have b61 : ¬ v 61 := u4x0 h.g37.c6838 b32 b39 b90
  have b74 : ¬ v 74 := u5x0 h.g20.c3727 b39 b40 b61 b68
  have b26 : v 26 := u5x1 h.g41.c7469 (neg2 b67) b77 b40 (neg2 b89)
  have b22 : v 22 := u4x0 h.g27.c4546 b74 b81 b88
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d10765 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 47 ∨ ¬ v 40 ∨ v 83 ∨ ¬ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u4x1 h.g48.c8481 (neg2 b61) b83 b49
  have b33 : v 33 := u4x1 h.g40.c7320 (neg2 b61) b83 b47
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10766 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10732 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10760 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b50 : ¬ v 50 := u5x2 h.g6.c729 (neg2 b78) b1 b6 b7
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b40 : v 40 := u8x0 (d10764 v h) b34 b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b61 : ¬ v 61 := u6x0 (d10765 v h) b47 (neg2 b40) b83 (neg2 b42) b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b35 : ¬ v 35 := u6x1 (d9807 v h) (neg2 b42) (neg2 b89) (neg2 b40) (neg2 b41) b70
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d10767 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b78 : ¬ v 78 := u5x1 (d10720 v h) b40 b33 b29 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b45 : ¬ v 45 := u6x0 (d10474 v h) (neg2 b6) (neg2 b34) b78 b85 (neg2 b48)
  have b71 : ¬ v 71 := u5x0 h.g20.c3646 b36 b40 b61 b68
  have b7 : ¬ v 7 := u8x0 (d10719 v h) b45 (neg2 b34) b47 (neg2 b6) (neg2 b42) b49 (neg2 b5)
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d10768 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 54 ∨ v 7 ∨ v 41 ∨ v 33 ∨ v 29 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b68 : v 68 := u5x4 h.g20.c3634 (neg2 b71) b36 b54 b41
  exact u4x4 h.g15.c3056 b29 b33 (neg2 b61) (neg2 b68)

theorem d10769 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 7 ∨ v 41 ∨ v 33 ∨ v 47 ∨ ¬ v 6 ∨ v 29 ∨ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4597 b1 b29 b36 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b71 : ¬ v 71 := u7x0 (d10768 v h) b54 b7 b41 b33 b29 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b61 : ¬ v 61 := u5x3 h.g16.c3145 (neg2 b78) b29 b55 b69
  have b62 : v 62 := u5x3 h.g16.c3160 (neg2 b78) b29 b33 b69
  have b75 : ¬ v 75 := u5x0 h.g24.c4222 b47 b54 b61 b68
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b82 : v 82 := u4x3 h.g47.c8328 (neg2 b56) b49 b75
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b74 : v 74 := u4x1 h.g43.c7658 b27 b41 (neg2 b90)
  have b22 : v 22 := u5x1 h.g13.c2662 (neg2 b78) b55 b27 b69
  have b46 : v 46 := u5x1 h.g24.c4213 (neg2 b74) b47 b61 b68
  have b25 : v 25 := u5x1 h.g13.c2554 (neg2 b74) b54 b27 b68
  exact u4x4 h.g3.c360 (neg2 b22) (neg2 b43) (neg2 b25) (neg2 b46)

theorem d10770 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u7x0 (d10766 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b40 : v 40 := u10x0 (d10767 v h) (neg2 b6) b29 (neg2 b34) b36 b85 (neg2 b42) b49 (neg2 b5) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b89 : v 89 := u13x0 (d10769 v h) b7 b41 b33 b47 (neg2 b6) b29 b36 b85 (neg2 b43) b49 (neg2 b5) b70
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b45 : v 45 := u4x0 h.g23.c4083 b47 (neg2 b63) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b50 : ¬ v 50 := u5x0 h.g46.c8166 b7 b75 b82 b49
  have b78 : v 78 := u6x3 (d10474 v h) (neg2 b45) (neg2 b6) (neg2 b34) b85 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b62 : v 62 := u5x3 h.g16.c3160 (neg2 b78) b29 b33 b69
  exact u4x4 h.g30.c4921 (neg2 b62) b36 b29 b90

theorem d10771 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 50 ∨ ¬ v 7 ∨ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b62 : ¬ v 62 := u7x3 (d9885 v h) b36 b29 b47 (neg2 b7) b6 b70
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  exact u4x4 h.g47.c8328 (neg2 b56) b49 b75 b82

theorem d10773 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 33 ∨ v 54 ∨ v 50 ∨ v 55 ∨ v 40 ∨ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b68 : v 68 := u5x4 h.g4.c529 (neg2 b71) b1 b54 b6
  have b64 : ¬ v 64 := u5x4 h.g4.c530 (neg2 b71) b1 b54 b6
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b61 : ¬ v 61 := u4x2 h.g15.c3038 b29 b50 (neg2 b68)
  have b41 : v 41 := u4x2 h.g19.c3526 b36 b50 b64
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b69 : ¬ v 69 := u5x4 h.g20.c3647 (neg2 b71) b36 b40 b61
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b83 : ¬ v 83 := u5x0 h.g6.c847 b6 b55 b62 b69
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  exact u5x5 h.g49.c8534 (neg2 b63) b49 b35 b83 (neg2 b91)

theorem d10774 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 7 ∨ v 40 ∨ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4597 b1 b29 b36 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b33 : ¬ v 33 := u10x0 (d10771 v h) b50 (neg2 b7) b6 b29 (neg2 b34) b36 b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u12x0 (d10773 v h) b33 b54 b50 b55 b40 b6 b29 (neg2 b34) b36 (neg2 b42) b49
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g6.c719 (neg2 b78) b1 b55 b6
  have b62 : v 62 := u5x3 h.g16.c3144 (neg2 b78) b29 b55 b35
  exact u4x4 h.g19.c3541 b36 b40 (neg2 b62) b64

theorem d10775 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 40 ∨ v 6 ∨ ¬ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7582 b6 (neg2 b83) b85
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d10776 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u10x0 (d10775 v h) b40 b6 (neg2 b34) b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b7 : ¬ v 7 := u12x1 (d10774 v h) b89 b40 b6 b29 (neg2 b34) b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b78 : ¬ v 78 := u5x0 h.g6.c720 b1 b55 b6 b7
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d10777 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 7 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b78 : ¬ v 78 := u5x0 h.g6.c720 b1 b55 b6 b7
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d10778 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 71 ∨ ¬ v 40 ∨ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b63 : v 63 := u11x4 (d10691 v h) b35 b7 b29 (neg2 b34) (neg2 b71) b41 b85 b49 (neg2 b5) b70
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  exact u4x4 h.g40.c7359 (neg2 b63) b47 b76 (neg2 b82)

theorem d10779 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 63 ∨ v 61 ∨ v 33 ∨ ¬ v 71 ∨ ¬ v 89 ∨ v 7 ∨ v 6 ∨ ¬ v 34 ∨ v 36 ∨ ¬ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b84 : ¬ v 84 := u4x0 h.g26.c4488 b49 b47 (neg2 b63)
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b35 : v 35 := u4x1 h.g47.c8292 (neg2 b54) b82 b49
  have b68 : ¬ v 68 := u5x0 h.g41.c7490 b33 b77 b84 (neg2 b89)
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  exact u5x5 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41 b68

theorem d10780 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 6 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : v 40 := u10x0 (d10776 v h) b6 b29 (neg2 b34) b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b89 : v 89 := u6x0 (d10777 v h) b7 b6 b29 b36 b85
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b33 : ¬ v 33 := u11x0 (d10778 v h) (neg2 b71) (neg2 b40) b6 b29 (neg2 b34) b85 (neg2 b42) b49 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b47 : v 47 := u12x0 (d10779 v h) (neg2 b63) b61 b33 (neg2 b71) (neg2 b89) b7 b6 (neg2 b34) b36 (neg2 b42) b49
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b84 : ¬ v 84 := u4x3 h.g49.c8520 (neg2 b63) b49 b76
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b55 : v 55 := u4x2 h.g7.c854 (neg2 b83) b6 (neg2 b64)
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  exact u5x5 h.g20.c3637 (neg2 b71) b36 (neg2 b55) b61 b68

theorem d10781 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d10723 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b34 : v 34 := u7x0 (d10766 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u7x0 (d10770 v h) b85 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b40 : v 40 := u10x0 (d10776 v h) b6 b29 (neg2 b34) b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b71 : ¬ v 71 := u10x0 (d10780 v h) b6 b29 (neg2 b34) b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b50 : ¬ v 50 := u5x2 h.g6.c729 (neg2 b78) b1 b6 b7
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  exact u5x5 h.g48.c8373 (neg2 b57) b7 b35 b83 b49

theorem d10784 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 29 ∨ v 90 ∨ ¬ v 36 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  exact u4x4 h.g37.c6865 (neg2 b62) b39 b32 b90

theorem d10785 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 55 ∨ v 90 ∨ ¬ v 7 ∨ v 47 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 85 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b46 : ¬ v 46 := u6x0 (d10784 v h) (neg2 b62) (neg2 b29) b90 (neg2 b36) (neg2 b43)
  have b81 : ¬ v 81 := u4x3 h.g36.c6684 (neg2 b56) b46 b75
  have b74 : ¬ v 74 := u5x0 h.g24.c4215 b46 b47 b61 b49
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10786 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 47 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b35 : v 35 := u12x0 (d10785 v h) b55 b90 (neg2 b7) b47 b34 (neg2 b36) (neg2 b85) (neg2 b43) b49 (neg2 b5) b70
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g18.c3355 (neg2 b85) b29 b33 b34 b70

theorem d10787 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 89 ∨ v 90 ∨ v 40 ∨ v 7 ∨ v 47 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 85 ∨ ¬ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b35 : v 35 := u7x1 (d10677 v h) b89 b7 b34 (neg2 b71) b41 b49
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b78 : ¬ v 78 := u4x2 h.g29.c4892 (neg2 b61) b29 (neg2 b85)
  have b83 : v 83 := u5x3 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b90
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  exact u4x4 h.g41.c7524 (neg2 b69) b40 b77 b47

theorem d10788 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 47 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u11x0 (d10786 v h) b47 b34 b41 (neg2 b36) (neg2 b85) (neg2 b42) (neg2 b43) b49 (neg2 b5) b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b71 : ¬ v 71 := u12x0 (d10787 v h) b89 b90 b40 b7 b47 b34 b41 (neg2 b36) (neg2 b85) (neg2 b42) b49
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b29 : v 29 := u7x1 (d10713 v h) b40 (neg2 b78) b7 b34 b41 b70
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b46 : ¬ v 46 := u6x0 (d10784 v h) (neg2 b62) (neg2 b29) b90 (neg2 b36) (neg2 b43)
  have b68 : v 68 := u5x4 h.g21.c3784 (neg2 b76) b41 b40 (neg2 b62)
  have b32 : v 32 := u8x6 (d9737 v h) (neg2 b68) (neg2 b76) b71 b7 b41 b34 b46
  have b39 : ¬ v 39 := u10x0 (d10716 v h) (neg2 b68) (neg2 b76) (neg2 b29) b7 b34 b71 b41 (neg2 b36) (neg2 b43)
  have b4 : v 4 := u4x0 h.g34.c6444 b71 b39 b46
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  exact u4x4 h.g0.c79 (neg2 b4) (neg2 b32) (neg2 b5) (neg2 b33)

theorem d10789 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 85 ∨ ¬ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  exact u5x5 h.g18.c3355 (neg2 b85) b29 b33 b34 b70

theorem d10790 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 35 ∨ ¬ v 40 ∨ v 7 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 85 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b56 : v 56 := u5x2 h.g7.c903 (neg2 b85) b1 b63 b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  exact u4x4 h.g17.c3276 (neg2 b82) b33 b34 b35

theorem d10791 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 34 ∨ v 70 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 85 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u11x0 (d10786 v h) b47 b34 b41 (neg2 b36) (neg2 b85) (neg2 b42) (neg2 b43) b49 (neg2 b5) b70
  have b40 : v 40 := u11x0 (d10788 v h) b47 b34 b41 (neg2 b36) (neg2 b85) (neg2 b42) (neg2 b43) b49 (neg2 b5) b70
  have b35 : ¬ v 35 := u7x0 (d10789 v h) (neg2 b40) b34 (neg2 b36) (neg2 b85) (neg2 b42) b70
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b55 : v 55 := u8x0 (d10790 v h) b35 (neg2 b40) b7 b34 (neg2 b36) (neg2 b85) b49
  have b29 : ¬ v 29 := u6x4 (d10540 v h) b41 (neg2 b55) b34 (neg2 b36) b70
  have b50 : ¬ v 50 := u5x0 h.g27.c4595 b1 b29 (neg2 b78) (neg2 b85)
  exact u4x4 h.g15.c3042 b29 b50 b34 b35

theorem d10792 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 7 ∨ v 50 ∨ v 34 ∨ ¬ v 85 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b35 : v 35 := u4x3 h.g15.c3042 b29 b50 b34
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d10793 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 56 ∨ ¬ v 47 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  exact u4x4 h.g17.c3276 (neg2 b82) b33 b34 b35

theorem d10794 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b85 : v 85 := u6x0 (d10781 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : v 47 := u10x0 (d10791 v h) b34 b70 b41 (neg2 b36) (neg2 b85) (neg2 b42) (neg2 b43) b49 (neg2 b5)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b29 : ¬ v 29 := u8x0 (d10793 v h) (neg2 b56) (neg2 b47) b34 (neg2 b36) (neg2 b42) (neg2 b43) b49
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b7 : ¬ v 7 := u7x1 (d10792 v h) b29 b50 b34 (neg2 b85) (neg2 b5) b70
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  exact u5x5 h.g7.c881 (neg2 b84) b7 b55 b6 (neg2 b64)

theorem d10795 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 40 ∨ v 29 ∨ ¬ v 34 ∨ ¬ v 85 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  exact u4x4 h.g40.c7380 (neg2 b63) b47 b33 b40

theorem d10796 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 47 ∨ ¬ v 56 ∨ v 50 ∨ v 6 ∨ v 89 ∨ v 90 ∨ v 40 ∨ v 29 ∨ v 41 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b83 : v 83 := u5x3 h.g29.c4780 (neg2 b57) b1 b29 b90
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b69 : ¬ v 69 := u5x0 h.g41.c7521 b40 b77 (neg2 b82) b47
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d10797 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 6 ∨ v 40 ∨ ¬ v 7 ∨ v 29 ∨ v 41 ∨ ¬ v 85 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b35 : v 35 := u11x0 (d10796 v h) b47 (neg2 b56) b50 b6 b89 b90 b40 b29 b41 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  exact u4x4 h.g40.c7380 (neg2 b63) b47 b33 b40

theorem d10798 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u7x0 (d10794 v h) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b85 : v 85 := u6x0 (d10781 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b6 : ¬ v 6 := u7x0 (d10795 v h) b40 b29 (neg2 b34) (neg2 b85) b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b47 : v 47 := u10x0 (d10797 v h) b6 b40 (neg2 b7) b29 b41 (neg2 b85) b49 (neg2 b5) b70
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u5x3 h.g18.c3352 (neg2 b85) b29 b33 b70
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b77 : ¬ v 77 := u4x0 h.g25.c4287 b49 (neg2 b56) b61
  have b46 : v 46 := u4x0 h.g23.c4101 (neg2 b56) (neg2 b63) b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4479 b49 (neg2 b56) (neg2 b63)
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  exact u5x5 h.g36.c6730 (neg2 b57) b4 b32 b39 b90

theorem d10799 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 29 ∨ ¬ v 34 ∨ ¬ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b61 : ¬ v 61 := u5x3 h.g18.c3352 (neg2 b85) b29 b33 b70
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b84 : ¬ v 84 := u4x0 h.g26.c4488 b49 b47 (neg2 b63)
  have b82 : ¬ v 82 := u4x0 h.g26.c4434 b47 (neg2 b63) b49
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  exact u5x5 h.g7.c904 (neg2 b85) b1 b56 (neg2 b57) b70

theorem d10800 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 90 ∨ v 50 ∨ v 6 ∨ v 7 ∨ v 29 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b64 : ¬ v 64 := u5x0 h.g30.c4970 b1 b29 b84 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4780 b1 b29 b83 b90
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d10801 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 47 ∨ v 6 ∨ v 7 ∨ v 29 ∨ v 41 ∨ ¬ v 85 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : v 55 := u7x0 (d10800 v h) b90 b50 b6 b7 b29 (neg2 b85)
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  exact u4x4 h.g15.c3038 b29 b50 (neg2 b61) (neg2 b68)

theorem d10802 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 50 ∨ v 7 ∨ v 29 ∨ ¬ v 85 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  exact u5x5 h.g29.c4784 (neg2 b57) b1 b29 (neg2 b78) (neg2 b85)

theorem d10803 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 6 ∨ v 7 ∨ v 29 ∨ v 41 ∨ ¬ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b35 : v 35 := u6x0 (d10802 v h) b50 b7 b29 (neg2 b85) b49
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b40 : v 40 := u9x0 (d10801 v h) b47 b6 b7 b29 b41 (neg2 b85) b49 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b61 : ¬ v 61 := u5x3 h.g18.c3352 (neg2 b85) b29 b33 b70
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4434 b47 (neg2 b63) b49
  exact u4x4 h.g47.c8328 (neg2 b56) b49 b75 b82

theorem d10804 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d10781 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u7x0 (d10794 v h) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u7x0 (d10798 v h) (neg2 b36) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u7x0 (d10799 v h) b29 (neg2 b34) (neg2 b85) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b47 : v 47 := u9x0 (d10803 v h) b6 b7 b29 b41 (neg2 b85) (neg2 b42) b49 b70
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b61 : ¬ v 61 := u5x3 h.g18.c3352 (neg2 b85) b29 b33 b70
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b55 : v 55 := u7x0 (d10800 v h) b90 b50 b6 b7 b29 (neg2 b85)
  have b77 : ¬ v 77 := u4x0 h.g25.c4287 b49 (neg2 b56) b61
  have b84 : ¬ v 84 := u4x0 h.g26.c4479 b49 (neg2 b56) (neg2 b63)
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  have b68 : ¬ v 68 := u5x0 h.g30.c5060 b29 b77 b84 (neg2 b85)
  exact u4x4 h.g21.c3760 (neg2 b75) b40 b41 b68

theorem d10805 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 62 ∨ v 40 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  exact u4x4 h.g47.c8328 (neg2 b56) b49 b75 b82

theorem d10806 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u6x0 (d10804 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b85 : v 85 := u6x0 (d10781 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b62 : ¬ v 62 := u5x3 h.g22.c3838 (neg2 b85) b36 b40 b70
  have b41 : v 41 := u5x3 h.g22.c3841 (neg2 b85) b36 b40 b70
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b46 : v 46 := u4x0 h.g23.c4101 (neg2 b56) (neg2 b63) b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4290 b49 (neg2 b56) (neg2 b63)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b47 : v 47 := u6x0 (d10805 v h) (neg2 b56) (neg2 b63) b62 b40 b49
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u5x5 h.g36.c6730 (neg2 b57) b4 b32 b39 b90

theorem d10807 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 47 ∨ ¬ v 78 ∨ v 84 ∨ v 7 ∨ v 36 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b62 : ¬ v 62 := u5x3 h.g22.c3838 (neg2 b85) b36 b40 b70
  have b55 : ¬ v 55 := u6x2 (d8913 v h) b47 b40 b84 b36 (neg2 b85)
  exact u5x5 h.g6.c714 (neg2 b78) b1 b55 b62 b7

theorem d10808 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 7 ∨ v 34 ∨ v 36 ∨ ¬ v 85 ∨ ¬ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8061 b7 b71 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u8x0 (d10807 v h) b47 (neg2 b78) b84 b7 b36 (neg2 b85) b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b89 : ¬ v 89 := u10x1 (d10758 v h) b55 (neg2 b40) (neg2 b78) (neg2 b6) b34 (neg2 b42) b49 (neg2 b5) b70
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b83 : ¬ v 83 := u5x2 (d10180 v h) b89 (neg2 b76) b34 b41
  have b33 : v 33 := u4x1 h.g41.c7509 (neg2 b68) b84 b47
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b61 : ¬ v 61 := u6x0 (d10765 v h) b47 (neg2 b40) b83 (neg2 b42) b49
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b63 : ¬ v 63 := u5x0 h.g49.c8534 b49 b35 b83 (neg2 b91)
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b50 : ¬ v 50 := u5x2 h.g7.c912 (neg2 b85) b1 b63 b7
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  exact u4x4 h.g19.c3526 b36 b50 b41 b64

theorem d10809 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d10781 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u6x0 (d10804 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b7 : ¬ v 7 := u7x0 (d10806 v h) b34 (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b6 : ¬ v 6 := u9x0 (d10808 v h) b7 b34 b36 (neg2 b85) (neg2 b42) b49 b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b29 : v 29 := u4x2 h.g28.c4733 (neg2 b55) b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b41 : v 41 := u5x3 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b70
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b46 : v 46 := u4x0 h.g23.c4101 (neg2 b56) (neg2 b63) b49
  have b47 : v 47 := u4x1 h.g24.c4245 (neg2 b75) (neg2 b63) b49
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b89 : v 89 := u4x3 h.g36.c6676 (neg2 b55) b39 b32
  exact u4x4 h.g18.c3463 (neg2 b89) b33 b34 b70

theorem d10810 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 85 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u5x0 h.g30.c4976 b1 b29 b36 (neg2 b85)
  have b50 : ¬ v 50 := u5x0 h.g27.c4598 b1 b29 b36 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4787 b1 b29 b36 (neg2 b85)
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d10811 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 48 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : v 85 := u6x0 (d10781 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u6x0 (d10804 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b34 : v 34 := u6x0 (d10809 v h) (neg2 b42) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  exact u3x3 (d10810 v h) b29 (neg2 b85) b36

theorem d10812 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 29 ∨ v 47 ∨ v 34 ∨ v 41 ∨ v 42 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u5x2 (d10337 v h) b41 b49 b40 b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4969 b1 b29 b84 b91
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  exact u5x5 h.g27.c4591 (neg2 b50) b1 b29 b82 b89

theorem d10813 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ ¬ v 7 ∨ ¬ v 6 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b64 : ¬ v 64 := u5x0 h.g30.c4969 b1 b29 b84 b91
  have b22 : v 22 := u4x0 h.g12.c2410 b26 b27 b64
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  exact u7x7 (d10075 v h) (neg2 b88) b56 b27 (neg2 b22) b41 (neg2 b36) b70

theorem d10814 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 7 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ v 85 ∨ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b35 : v 35 := u11x0 (d10813 v h) b29 (neg2 b7) (neg2 b6) b34 b41 (neg2 b36) b42 b49 (neg2 b5) b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b77 : ¬ v 77 := u5x0 h.g21.c3796 b42 b54 b41 b68
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b78 : ¬ v 78 := u5x0 h.g6.c713 b1 b55 b62 (neg2 b64)
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b91 : v 91 := u5x4 h.g30.c4969 (neg2 b64) b1 b29 b84
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b81 : ¬ v 81 := u5x0 h.g6.c794 b4 b55 b62 (neg2 b64)
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10815 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 77 ∨ v 84 ∨ v 62 ∨ v 55 ∨ ¬ v 29 ∨ v 47 ∨ v 41 ∨ ¬ v 36 ∨ v 85 ∨ v 42 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b38 : v 38 := u4x0 h.g20.c3600 b40 b41 b42
  have b69 : ¬ v 69 := u5x0 h.g41.c7518 b40 b77 b84 b47
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b78 : ¬ v 78 := u5x0 h.g6.c712 b1 b55 b62 b69
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  have b3 : v 3 := u4x0 h.g33.c5808 b31 b78 b45
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d10818 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 68 ∨ v 54 ∨ v 62 ∨ v 55 ∨ ¬ v 7 ∨ v 63 ∨ v 34 ∨ v 41 ∨ v 85 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b71 : ¬ v 71 := u5x0 h.g4.c523 b1 b54 b61 b68
  have b69 : v 69 := u11x1 (d10711 v h) b62 b61 b55 (neg2 b7) (neg2 b6) b71 b85 b49 (neg2 b5) (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  exact u5x5 h.g22.c3980 (neg2 b91) b42 b56 b63 (neg2 b69)

theorem d10819 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 69 ∨ v 77 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g38.c7038 (neg2 b69) b39 b77 b46

theorem d10820 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b29 : v 29 := u10x0 (d10814 v h) (neg2 b7) b34 b41 (neg2 b36) b85 b42 b49 b70 (neg2 b48)
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b40 : v 40 := u12x0 (d10815 v h) b77 b84 b62 b55 (neg2 b29) b47 b41 (neg2 b36) b85 b42 (neg2 b43)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b61 : v 61 := u14x0 (d10818 v h) b68 b54 b62 b55 (neg2 b7) b63 b34 b41 b85 b42 b49 (neg2 b5) (neg2 b48)
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b32 : ¬ v 32 := u6x0 (d10819 v h) (neg2 b69) b77 (neg2 b29) (neg2 b36) (neg2 b43)
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  have b46 : v 46 := u5x1 h.g36.c6697 (neg2 b56) b32 b82 b89
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d10821 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 75 ∨ ¬ v 64 ∨ v 84 ∨ v 62 ∨ v 55 ∨ v 77 ∨ v 7 ∨ v 47 ∨ ¬ v 6 ∨ v 34 ∨ v 41 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b81 : ¬ v 81 := u5x0 h.g6.c795 b4 b55 b62 b7
  have b88 : ¬ v 88 := u5x4 h.g37.c6896 (neg2 b64) b4 b77 b84
  have b26 : v 26 := u4x0 h.g39.c7176 (neg2 b75) b81 b47
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d10822 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 55 ∨ ¬ v 33 ∨ v 29 ∨ v 7 ∨ ¬ v 6 ∨ v 34 ∨ v 41 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b50 : ¬ v 50 := u5x0 h.g27.c4591 b1 b29 b82 b89
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b91 : v 91 := u5x4 h.g30.c4969 (neg2 b64) b1 b29 b84
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b4 : v 4 := u13x0 (d10821 v h) (neg2 b75) (neg2 b64) b84 b62 b55 b77 b7 b47 (neg2 b6) b34 b41 (neg2 b5)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u4x4 h.g36.c6699 (neg2 b56) b46 b32 b82

theorem d10823 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 33 ∨ v 29 ∨ v 7 ∨ v 63 ∨ ¬ v 6 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u8x0 (d10812 v h) b29 b47 b34 b41 b42 b49 b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b35 : v 35 := u4x1 h.g46.c8082 b7 b42 b49
  have b89 : v 89 := u12x0 (d10822 v h) b55 (neg2 b33) b29 b7 (neg2 b6) b34 b41 b42 b49 (neg2 b5) (neg2 b48)
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b90 : ¬ v 90 := u4x3 h.g43.c7676 b27 b34 b41
  have b83 : ¬ v 83 := u4x0 h.g14.c2799 b27 b55 b28
  have b50 : v 50 := u4x1 h.g12.c2394 b22 b27 b28
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  exact u5x5 h.g4.c534 (neg2 b71) b1 (neg2 b50) b61 b7

theorem d10824 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 29 ∨ v 7 ∨ v 63 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u8x0 (d10812 v h) b29 b47 b34 b41 b42 b49 b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b55 : v 55 := u13x0 (d10823 v h) (neg2 b33) b29 b7 b63 (neg2 b6) b34 b41 (neg2 b36) b42 b49 b70 (neg2 b48)
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : ¬ v 31 := u4x0 h.g3.c391 (neg2 b38) (neg2 b33) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b78 : ¬ v 78 := u5x3 h.g29.c4882 (neg2 b61) b29 (neg2 b71) b90
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d10825 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 7 ∨ v 63 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b33 : ¬ v 33 := u11x0 (d10824 v h) b29 b7 b63 (neg2 b6) b34 (neg2 b36) (neg2 b43) b49 b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b61 : v 61 := u5x3 h.g4.c523 (neg2 b71) b1 b54 b68
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b91 : v 91 := u5x4 h.g30.c4969 (neg2 b64) b1 b29 b84
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : ¬ v 75 := u13x1 (d10821 v h) b4 (neg2 b64) b84 b62 b55 b77 b7 b47 (neg2 b6) b34 b41 (neg2 b5)
  exact u4x4 h.g47.c8334 (neg2 b56) b49 b75 b42

theorem d10826 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10820 v h) b34 (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b29 : v 29 := u10x0 (d10825 v h) b7 b63 (neg2 b6) b34 (neg2 b36) (neg2 b43) b49 b70 (neg2 b48)
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b78 : ¬ v 78 := u5x0 h.g6.c714 b1 b55 b62 b7
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b40 : v 40 := u12x0 (d10815 v h) b77 b84 b62 b55 (neg2 b29) b47 b41 (neg2 b36) b85 b42 (neg2 b43)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d10819 v h) (neg2 b69) b77 (neg2 b29) (neg2 b36) (neg2 b43)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d10827 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u7x0 (d10826 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b71 : ¬ v 71 := u9x6 (d10685 v h) b47 b62 b35 b89 b29 b63 b49 b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : v 69 := u11x1 (d10711 v h) b62 b61 b55 (neg2 b7) (neg2 b6) b71 b85 b49 (neg2 b5) (neg2 b48)
  have b90 : ¬ v 90 := u5x0 h.g22.c3954 b41 b56 b63 b42
  have b83 : v 83 := u5x3 h.g29.c4780 (neg2 b57) b1 b29 b90
  exact u5x5 h.g45.c8005 (neg2 b69) b41 b77 (neg2 b83) b91

theorem d10828 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 47 ∨ v 62 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 7 ∨ v 29 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b89 : v 89 := u9x3 (d10685 v h) b47 b62 b35 b29 b63 (neg2 b71) b49 b70
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u4x4 h.g14.c2971 (neg2 b89) b26 b63 b70

theorem d10829 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ v 63 ∨ ¬ v 71 ∨ v 6 ∨ ¬ v 7 ∨ v 29 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b35 : v 35 := u11x0 (d10828 v h) b47 b62 b63 (neg2 b71) (neg2 b7) b29 b42 b49 (neg2 b5) b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  exact u5x5 h.g4.c529 (neg2 b71) b1 b54 b6 b68

theorem d10830 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u7x0 (d10826 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10827 v h) (neg2 b7) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b47 : v 47 := u11x0 (d10829 v h) b62 b63 (neg2 b71) b6 (neg2 b7) b29 b42 b49 (neg2 b5) b70
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  exact u5x5 h.g4.c523 (neg2 b71) b1 b54 b61 b68

theorem d10831 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 40 ∨ v 33 ∨ v 63 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 71 ∨ ¬ v 35 ∨ v 29 ∨ v 41 ∨ ¬ v 36 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u5x2 h.g21.c3768 (neg2 b76) b41 (neg2 b62) b42
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7512 b33 (neg2 b82) b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7323 b33 (neg2 b82) b47
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b50 : ¬ v 50 := u5x2 h.g4.c532 (neg2 b71) b1 b61 b68
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b88 : v 88 := u4x3 h.g43.c7666 b27 (neg2 b76) b41
  have b28 : v 28 := u4x3 h.g12.c2394 b22 b50 b27
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b32 : v 32 := u5x1 h.g18.c3430 (neg2 b88) b33 b63 b70
  have b25 : v 25 := u5x1 h.g14.c2932 (neg2 b88) b56 b27 b70
  exact u4x4 h.g3.c333 (neg2 b25) (neg2 b32) (neg2 b28) (neg2 b35)

theorem d10832 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b7 : ¬ v 7 := u7x0 (d10830 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b35 : v 35 := u4x1 h.g46.c8082 b7 b42 b49
  have b34 : v 34 := u7x0 (d10826 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b63 : ¬ v 63 := u8x1 (d10699 v h) (neg2 b6) (neg2 b36) b85 (neg2 b43) b49 (neg2 b5) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b40 : v 40 := u10x0 (d10692 v h) b89 b33 b47 b7 b29 (neg2 b71) b41 b49 b70
  have b59 : v 59 := u4x2 h.g23.c4080 b45 b47 b49
  have b62 : ¬ v 62 := u15x0 (d10831 v h) (neg2 b40) b33 b63 b47 (neg2 b6) (neg2 b71) (neg2 b35) b29 b41 (neg2 b36) b42 b49 (neg2 b5) b70
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b80 : ¬ v 80 := u5x0 h.g25.c4377 b45 b47 b62 b49
  have b68 : ¬ v 68 := u5x0 h.g41.c7491 b33 b77 b84 b47
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b19 : v 19 := u4x0 h.g39.c7158 b33 b80 b47
  have b15 : v 15 := u5x1 h.g10.c1822 (neg2 b71) b54 (neg2 b59) b68
  exact u4x4 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b19) (neg2 b40)

theorem d10833 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u7x0 (d10826 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u7x0 (d10830 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b6 : ¬ v 6 := u7x0 (d10832 v h) (neg2 b36) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b57 : ¬ v 57 := u5x0 h.g48.c8361 b7 b76 b42 b49
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b91 : v 91 := u5x4 h.g44.c7873 (neg2 b64) b6 b77 b41
  have b90 : ¬ v 90 := u5x4 h.g44.c7874 (neg2 b64) b6 b77 b41
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b40 : v 40 := u4x2 h.g22.c4005 (neg2 b91) b42 b41
  have b55 : ¬ v 55 := u4x2 h.g22.c3996 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  exact u4x4 h.g29.c4888 (neg2 b61) b29 b83 b90

theorem d10834 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 7 ∨ v 34 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u4x4 h.g14.c2971 (neg2 b89) b26 b63 b70

theorem d10835 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 29 ∨ v 34 ∨ v 36 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b35 : v 35 := u5x2 (d10730 v h) b29 b89 b34 b36
  have b50 : ¬ v 50 := u5x0 h.g27.c4597 b1 b29 b36 b89
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u5x5 h.g29.c4786 (neg2 b57) b1 b29 b36 b90

theorem d10836 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 71 ∨ v 7 ∨ v 29 ∨ v 34 ∨ v 36 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b54 : v 54 := u5x2 h.g20.c3636 (neg2 b71) b36 b41 b42
  have b61 : v 61 := u5x3 h.g4.c534 (neg2 b71) b1 (neg2 b50) b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  exact u4x4 h.g29.c4894 (neg2 b61) b29 b36 b90

theorem d10837 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 29 ∨ v 34 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10835 v h) b29 b34 b36 b42 b49 (neg2 b5) b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b41 : v 41 := u8x0 (d10836 v h) (neg2 b71) b7 b29 b34 b36 b42 b70
  have b40 : v 40 := u11x0 (d10742 v h) (neg2 b71) (neg2 b6) b7 b34 b36 b85 (neg2 b43) b49 b70 (neg2 b48)
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d10838 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 34 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u8x0 (d10835 v h) b29 b34 b36 b42 b49 (neg2 b5) b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b6 : ¬ v 6 := u8x0 (d10837 v h) b29 b34 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  exact u5x5 h.g29.c4786 (neg2 b57) b1 b29 b36 b90

theorem d10839 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 89 ∨ ¬ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b71 : ¬ v 71 := u5x2 h.g27.c4588 (neg2 b50) b1 b36 b89
  have b75 : v 75 := u5x2 h.g27.c4579 (neg2 b50) b1 b36 b89
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b35 : v 35 := u4x1 h.g48.c8487 (neg2 b61) b42 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b74 : ¬ v 74 := u5x2 h.g35.c6526 (neg2 b50) b4 b82 b89
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10840 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 54 ∨ v 40 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b71 : ¬ v 71 := u5x0 h.g20.c3648 b36 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : v 69 := u11x1 (d10711 v h) b62 b61 b55 (neg2 b7) (neg2 b6) b71 b85 b49 (neg2 b5) (neg2 b48)
  exact u4x4 h.g41.c7522 (neg2 b69) b40 b77 b91

theorem d10841 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ v 34 ∨ v 36 ∨ v 85 ∨ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b41 : v 41 := u10x0 (d10839 v h) b89 (neg2 b7) b34 b36 b85 b42 b49 (neg2 b5) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b35 : v 35 := u12x0 (d10840 v h) b54 b40 (neg2 b6) (neg2 b7) b34 b36 b85 b42 b49 (neg2 b5) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b76 : v 76 := u5x2 h.g29.c4768 (neg2 b57) b1 b36 b90
  exact u5x5 (d9154 v h) b68 (neg2 b26) (neg2 b76) (neg2 b5) b54

theorem d10842 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 6 ∨ v 34 ∨ v 36 ∨ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  exact u5x5 h.g31.c5089 (neg2 b69) b36 b77 (neg2 b78) b91

theorem d10843 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 61 ∨ v 33 ∨ ¬ v 78 ∨ v 83 ∨ v 6 ∨ v 36 ∨ v 42 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  exact u4x4 h.g31.c5092 (neg2 b69) b36 b77 b91

theorem d10845 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 56 ∨ ¬ v 57 ∨ v 40 ∨ ¬ v 47 ∨ v 90 ∨ v 33 ∨ ¬ v 78 ∨ v 83 ∨ v 6 ∨ ¬ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b74 : ¬ v 74 := u5x2 h.g36.c6715 (neg2 b57) b4 b83 b90
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  have b22 : v 22 := u4x0 h.g27.c4549 b74 (neg2 b78) b88
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26) (neg2 b47)

theorem d10846 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b41 : v 41 := u10x0 (d10839 v h) b89 (neg2 b7) b34 b36 b85 b42 b49 (neg2 b5) (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10841 v h) (neg2 b7) b34 b36 b85 b42 b49 b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b35 : v 35 := u7x0 (d10842 v h) (neg2 b78) b6 b34 b36 b42 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b47 : v 47 := u9x0 (d10843 v h) b61 b33 (neg2 b78) b83 b6 b36 b42 b49
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b91 : v 91 := u5x4 h.g41.c7516 (neg2 b69) b40 b77 b84
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b4 : v 4 := u12x0 (d10845 v h) b56 (neg2 b57) b40 (neg2 b47) b90 b33 (neg2 b78) b83 b6 (neg2 b43) b70
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u4x4 h.g37.c6888 (neg2 b63) b46 b32 b83

theorem d10847 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b7 : ¬ v 7 := u7x0 (d10846 v h) b34 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b35 : v 35 := u4x1 h.g46.c8082 b7 b42 b49
  have b29 : v 29 := u7x0 (d10838 v h) b34 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u11x0 (d10742 v h) (neg2 b71) (neg2 b6) b7 b34 b36 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b54 : v 54 := u5x2 h.g20.c3636 (neg2 b71) b36 b41 b42
  have b62 : ¬ v 62 := u6x1 (d10621 v h) (neg2 b71) b41 b34 b36 b70
  have b89 : v 89 := u5x4 h.g27.c4588 (neg2 b50) b1 (neg2 b71) b36
  have b61 : v 61 := u5x3 h.g4.c534 (neg2 b71) b1 (neg2 b50) b7
  have b57 : ¬ v 57 := u5x3 h.g4.c537 (neg2 b71) b1 (neg2 b50) b7
  have b75 : v 75 := u5x2 h.g46.c8172 (neg2 b50) b7 b42 b49
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b63 : ¬ v 63 := u4x2 h.g24.c4245 (neg2 b75) b47 b49
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b12 : v 12 := u4x1 h.g10.c1675 (neg2 b89) b63 b70
  have b91 : ¬ v 91 := u5x0 h.g8.c1072 b7 (neg2 b50) b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b14 : ¬ v 14 := u4x2 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b35)
  have b67 : ¬ v 67 := u5x0 h.g45.c7966 b27 b34 b84 b91
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b60 : ¬ v 60 := u5x0 h.g29.c4858 b22 (neg2 b71) b36 b90
  have b53 : ¬ v 53 := u4x1 h.g12.c2397 b22 b57 b28
  have b83 : ¬ v 83 := u4x0 h.g14.c2799 b27 b55 b28
  have b72 : v 72 := u4x1 h.g46.c8091 b14 b42 b49
  have b11 : v 11 := u4x0 h.g8.c1144 b53 b60 b67
  have b32 : v 32 := u4x0 h.g16.c3130 (neg2 b54) b34 b67
  have b4 : v 4 := u5x1 h.g7.c993 (neg2 b88) (neg2 b50) b63 b7
  exact u7x7 (d8971 v h) b90 b83 (neg2 b61) (neg2 b11) (neg2 b32) (neg2 b72) (neg2 b4)

theorem d10848 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b7 : ¬ v 7 := u7x0 (d10846 v h) b34 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b6 : ¬ v 6 := u7x0 (d10847 v h) b34 b85 (neg2 b43) b49 b70 (neg2 b48)
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  exact u5x5 h.g29.c4777 (neg2 b57) b1 (neg2 b71) b36 b90

theorem d10849 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 42 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b90 : ¬ v 90 := u5x0 h.g14.c2980 b27 b56 b63 b70
  exact u5x5 h.g29.c4786 (neg2 b57) b1 b29 b36 b90

theorem d10850 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 6 ∨ ¬ v 7 ∨ v 29 ∨ ¬ v 34 ∨ v 85 ∨ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b71 : ¬ v 71 := u11x4 (d10828 v h) b35 b47 b62 b63 (neg2 b7) b29 b42 b49 (neg2 b5) b70
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d10851 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 33 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 85 ∨ v 42 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  exact u4x4 h.g18.c3457 (neg2 b89) b33 b63 b70

theorem d10853 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 62 ∨ v 47 ∨ v 33 ∨ v 6 ∨ v 29 ∨ v 36 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b83 : ¬ v 83 := u5x0 h.g7.c857 b6 (neg2 b50) b62 (neg2 b64)
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  exact u5x5 h.g40.c7373 (neg2 b63) b47 b33 b83 (neg2 b89)

theorem d10854 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ v 6 ∨ ¬ v 7 ∨ v 29 ∨ v 36 ∨ v 42 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b62 : ¬ v 62 := u7x3 (d9885 v h) b36 b29 b47 (neg2 b7) b6 b70
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b57 : v 57 := u9x0 (d10853 v h) b62 b47 b33 b6 b29 b36 b42 b70
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b77 : ¬ v 77 := u4x2 h.g47.c8343 (neg2 b56) b49 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b64 : ¬ v 64 := u5x0 h.g44.c7868 b6 b77 b84 (neg2 b90)
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  exact u4x4 h.g15.c3055 b29 b33 (neg2 b61) b64

theorem d10855 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 29 ∨ ¬ v 34 ∨ v 36 ∨ v 85 ∨ v 42 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10849 v h) (neg2 b7) b29 (neg2 b34) b36 b42 b49 (neg2 b5) b70
  have b33 : ¬ v 33 := u10x0 (d10850 v h) b6 (neg2 b7) b29 (neg2 b34) b85 b42 b49 b70 (neg2 b48)
  have b41 : v 41 := u9x0 (d10851 v h) b33 b6 b29 b36 b85 b42 b49 b70
  have b47 : v 47 := u9x0 (d10854 v h) b33 b6 (neg2 b7) b29 b36 b42 b49 b70
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b77 : ¬ v 77 := u4x2 h.g47.c8343 (neg2 b56) b49 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4476 b49 (neg2 b56) b62
  have b64 : ¬ v 64 := u5x0 h.g44.c7868 b6 b77 b84 (neg2 b90)
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  exact u4x4 h.g15.c3055 b29 b33 (neg2 b61) b64

theorem d10856 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 71 ∨ v 7 ∨ v 29 ∨ v 36 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4786 b1 b29 b36 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  exact u5x5 h.g4.c534 (neg2 b71) b1 (neg2 b50) b61 b7

theorem d10857 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 33 ∨ v 47 ∨ ¬ v 6 ∨ v 7 ∨ v 29 ∨ v 36 ∨ v 85 ∨ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b89 : v 89 := u13x0 (d10769 v h) b7 b41 b33 b47 (neg2 b6) b29 b36 b85 (neg2 b43) b49 (neg2 b5) b70
  have b61 : v 61 := u5x3 h.g4.c534 (neg2 b71) b1 (neg2 b50) b7
  exact u4x4 h.g18.c3460 (neg2 b89) b33 (neg2 b61) b70

theorem d10858 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b34 : v 34 := u6x0 (d10848 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u9x0 (d10855 v h) b29 (neg2 b34) b36 b85 b42 b49 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b41 : v 41 := u13x0 (d10857 v h) b33 b47 (neg2 b6) b7 b29 b36 b85 b42 (neg2 b43) b49 (neg2 b5) b70
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d10859 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b36 : ¬ v 36 := u6x0 (d10833 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b34 : v 34 := u6x0 (d10848 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u9x0 (d10855 v h) b29 (neg2 b34) b36 b85 b42 b49 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b6 : ¬ v 6 := u6x0 (d10858 v h) b85 (neg2 b43) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u4x2 h.g8.c1051 (neg2 b90) b6 b70
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4476 b49 (neg2 b56) b62
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b64 : ¬ v 64 := u5x0 h.g44.c7868 b6 b77 b84 (neg2 b90)
  have b78 : v 78 := u4x2 h.g42.c7579 b6 (neg2 b76) b85
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  exact u5x5 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b61 b42

theorem d10860 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 34 ∨ v 41 ∨ ¬ v 36 ∨ ¬ v 85 ∨ v 42 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : v 40 := u4x1 h.g21.c3762 (neg2 b75) b41 b42
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b83 : v 83 := u5x3 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b47
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b32 : ¬ v 32 := u6x0 (d10819 v h) (neg2 b69) b77 (neg2 b29) (neg2 b36) (neg2 b43)
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  have b46 : v 46 := u5x1 h.g36.c6697 (neg2 b56) b32 b82 b89
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d10861 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b85 : v 85 := u5x0 (d10859 v h) (neg2 b43) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b7 : ¬ v 7 := u10x0 (d10860 v h) b34 b41 (neg2 b36) (neg2 b85) b42 (neg2 b43) b49 (neg2 b5) b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b63 : v 63 := u10x2 (d10825 v h) b29 b7 (neg2 b6) b34 (neg2 b36) (neg2 b43) b49 b70 (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  exact u4x4 h.g49.c8523 (neg2 b63) b49 b76 b42

theorem d10862 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10859 v h) (neg2 b43) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b7 : ¬ v 7 := u10x0 (d10860 v h) b34 b41 (neg2 b36) (neg2 b85) b42 (neg2 b43) b49 (neg2 b5) b70
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u8x0 (d10861 v h) (neg2 b6) b34 (neg2 b36) (neg2 b43) b49 b70 (neg2 b48)
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b57 : ¬ v 57 := u5x0 h.g48.c8361 b7 b76 b42 b49
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b40 : v 40 := u4x1 h.g21.c3762 (neg2 b75) b41 b42
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b13 : ¬ v 13 := u4x2 h.g1.c215 (neg2 b8) (neg2 b43) (neg2 b48)
  have b12 : ¬ v 12 := u4x2 h.g1.c193 (neg2 b8) (neg2 b36) (neg2 b40)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  exact u5x5 h.g9.c1285 (neg2 b75) b12 b54 b13 b68

theorem d10863 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b85 : v 85 := u5x0 (d10859 v h) (neg2 b43) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u10x0 (d10860 v h) b34 b41 (neg2 b36) (neg2 b85) b42 (neg2 b43) b49 (neg2 b5) b70
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b6 : ¬ v 6 := u7x0 (d10862 v h) b34 (neg2 b36) (neg2 b43) b49 b70 (neg2 b48)
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b29 : v 29 := u5x1 h.g17.c3346 (neg2 b85) (neg2 b54) b34 b70
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  exact u6x6 (d10512 v h) (neg2 b89) b41 b34 (neg2 b36) (neg2 b29) b70

theorem d10864 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10859 v h) (neg2 b43) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u6x0 (d10863 v h) (neg2 b36) (neg2 b43) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u7x0 (d10799 v h) b29 (neg2 b34) (neg2 b85) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b40 : v 40 := u4x1 h.g21.c3762 (neg2 b75) b41 b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b63 : ¬ v 63 := u4x2 h.g24.c4245 (neg2 b75) b47 b49
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b54 : ¬ v 54 := u5x2 h.g17.c3340 (neg2 b85) b29 b63 b70
  have b33 : v 33 := u5x2 h.g18.c3349 (neg2 b85) b29 b63 b70
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b71 : ¬ v 71 := u5x0 h.g4.c530 b1 b54 b6 (neg2 b64)
  exact u4x4 h.g45.c8064 b7 b71 b42 b49

theorem d10865 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 36 ∨ ¬ v 85 ∨ v 42 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  exact u5x5 h.g21.c3817 (neg2 b85) b36 b56 b63 b70

theorem d10866 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 83 ∨ v 90 ∨ v 33 ∨ v 36 ∨ ¬ v 85 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : v 40 := u6x0 (d9910 v h) (neg2 b85) b33 b36 b47 b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b63 : ¬ v 63 := u5x0 h.g40.c7372 b47 b33 b83 b90
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  exact u5x5 h.g7.c910 (neg2 b85) b1 (neg2 b50) b63 b70

theorem d10867 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b42 : ¬ v 42 := u5x0 (d10811 v h) (neg2 b43) (neg2 b48) b49 b70
  have b85 : v 85 := u5x0 (d10859 v h) (neg2 b43) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u5x0 (d10864 v h) (neg2 b43) b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b77 : ¬ v 77 := u5x2 (d9286 v h) b49 b42 b36 (neg2 b85)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b7 : v 7 := u4x0 h.g45.c8064 b71 b42 b49
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b35 : v 35 := u6x0 (d10865 v h) b36 (neg2 b85) b42 b49 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b6 : ¬ v 6 := u9x0 (d10866 v h) b83 b90 b33 b36 (neg2 b85) b42 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x0 h.g43.c7696 b6 b34 b82 b89
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b40 : v 40 := u5x1 h.g20.c3738 (neg2 b75) b54 b61 b42
  have b47 : v 47 := u4x1 h.g24.c4242 (neg2 b75) b61 b49
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d10868 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 63 ∨ ¬ v 57 ∨ v 41 ∨ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b68 : ¬ v 68 := u4x3 h.g17.c3284 (neg2 b83) b34 b55
  have b35 : v 35 := u4x3 h.g17.c3285 (neg2 b83) b34 b55
  have b71 : ¬ v 71 := u5x0 h.g4.c526 b1 b54 (neg2 b57) b68
  exact u10x10 (d10709 v h) (neg2 b35) (neg2 b7) b34 b63 b71 b41 b85 (neg2 b42) (neg2 b5) b70

theorem d10869 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b83 : ¬ v 83 := u10x0 (d10868 v h) b63 (neg2 b57) b41 b34 (neg2 b42) (neg2 b7) b85 (neg2 b5) b70
  have b71 : ¬ v 71 := u5x2 h.g29.c4773 (neg2 b57) b1 b83 b43
  have b76 : v 76 := u5x2 h.g29.c4762 (neg2 b57) b1 b83 b90
  have b35 : ¬ v 35 := u10x0 (d10709 v h) (neg2 b7) b34 b63 b71 b41 b85 (neg2 b42) (neg2 b5) b70
  have b69 : ¬ v 69 := u4x3 h.g21.c3788 (neg2 b76) b41 b40
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b33 : v 33 := u7x0 (d9497 v h) b41 b83 b84 b34 b35 (neg2 b76)
  have b78 : ¬ v 78 := u5x0 h.g6.c715 b1 b55 (neg2 b57) b69
  have b4 : ¬ v 4 := u8x0 (d10673 v h) (neg2 b33) (neg2 b68) (neg2 b7) (neg2 b6) (neg2 b42) (neg2 b5) (neg2 b48)
  exact u4x4 h.g34.c6436 b4 b71 b78 b85

theorem d10871 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 78 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr z))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4776 b1 (neg2 b71) (neg2 b78) b43
  exact u4x4 (d10562 v h) (neg2 b71) b57 (neg2 b78) b43

theorem d10872 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 63 ∨ v 35 ∨ ¬ v 78 ∨ v 6 ∨ v 40 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b75 : v 75 := u5x2 h.g27.c4578 (neg2 b50) b1 (neg2 b78) b43
  have b69 : v 69 := u5x4 h.g6.c727 (neg2 b78) b1 (neg2 b50) b6
  exact u4x4 h.g41.c7531 (neg2 b69) b40 (neg2 b75) b91

theorem d10873 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 57 ∨ v 61 ∨ ¬ v 78 ∨ v 40 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : v 75 := u5x2 h.g27.c4578 (neg2 b50) b1 (neg2 b78) b43
  have b69 : v 69 := u5x4 h.g6.c724 (neg2 b78) b1 (neg2 b50) (neg2 b57)
  exact u4x4 h.g21.c3755 (neg2 b75) b40 b61 (neg2 b69)

theorem d10874 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 90 ∨ ¬ v 78 ∨ v 40 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u4x2 h.g28.c4740 (neg2 b56) b43 (neg2 b78)
  have b62 : v 62 := u5x3 h.g25.c4314 (neg2 b78) b43 (neg2 b56) b49
  exact u4x4 h.g40.c7342 (neg2 b62) b40 (neg2 b75) b90

theorem d10875 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 91 ∨ ¬ v 76 ∨ v 35 ∨ ¬ v 41 ∨ v 6 ∨ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b68 : v 68 := u4x3 h.g5.c664 (neg2 b76) b6 b54
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c342 (neg2 b36) (neg2 b28) (neg2 b42)
  exact u4x4 h.g12.c2410 b22 b26 b27 b64

theorem d10876 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ v 71 ∨ ¬ v 29 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d10877 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 76 ∨ ¬ v 78 ∨ ¬ v 41 ∨ v 6 ∨ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b68 : v 68 := u4x3 h.g5.c664 (neg2 b76) b6 b54
  have b91 : v 91 := u12x1 (d10875 v h) b54 (neg2 b76) b35 (neg2 b41) b6 b34 (neg2 b42) (neg2 b7) (neg2 b36) b49 (neg2 b5)
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b84 : ¬ v 84 := u5x3 h.g48.c8348 (neg2 b56) b49 b35 (neg2 b91)
  have b90 : v 90 := u6x1 (d10874 v h) (neg2 b56) (neg2 b78) b40 b43 b49
  exact u4x4 h.g45.c7994 (neg2 b68) b34 b84 (neg2 b90)

theorem d10878 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10869 v h) b34 (neg2 b42) (neg2 b7) b85 b49 b70 (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b57 : v 57 := u9x0 (d10872 v h) b63 b35 (neg2 b78) b6 b40 b43 b49 b70
  have b76 : v 76 := u5x2 h.g29.c4764 (neg2 b57) b1 b83 b43
  have b54 : v 54 := u13x0 (d10877 v h) (neg2 b76) (neg2 b78) (neg2 b41) b6 b34 (neg2 b42) (neg2 b7) (neg2 b36) b43 b49 (neg2 b5) b70
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  exact u7x7 (d10876 v h) (neg2 b32) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)

theorem d10879 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b45 : v 45 := u8x1 (d10719 v h) (neg2 b7) (neg2 b34) b47 (neg2 b6) (neg2 b42) b49 (neg2 b5)
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b78 : v 78 := u6x3 (d10474 v h) (neg2 b45) (neg2 b6) (neg2 b34) b85 (neg2 b48)
  exact u5x5 h.g25.c4323 (neg2 b78) b43 b47 b62 b49

theorem d10880 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 71 ∨ v 41 ∨ v 29 ∨ ¬ v 34 ∨ v 40 ∨ ¬ v 7 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b63 : v 63 := u11x4 (d10686 v h) b35 b40 b29 (neg2 b34) (neg2 b71) b41 b85 b49 b70 (neg2 b48)
  exact u4x4 h.g23.c4029 b43 b47 (neg2 b63) b49

theorem d10881 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10879 v h) (neg2 b34) (neg2 b42) (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b78 : ¬ v 78 := u6x3 (d10538 v h) (neg2 b71) b43 b41 b49 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b33 : ¬ v 33 := u11x0 (d10880 v h) (neg2 b71) b41 b29 (neg2 b34) b40 (neg2 b7) b85 b49 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b54 : v 54 := u5x2 h.g24.c4116 (neg2 b71) b43 b61 b49
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b35 : v 35 := u4x3 h.g17.c3270 (neg2 b82) b33 b62
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  exact u4x4 h.g20.c3626 b39 b40 b41 (neg2 b69)

theorem d10882 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 76 ∨ ¬ v 71 ∨ v 35 ∨ v 29 ∨ v 40 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  exact u9x9 (d10685 v h) b47 b62 b35 b89 b29 b63 (neg2 b71) b49 b70

theorem d10883 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10879 v h) (neg2 b34) (neg2 b42) (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : v 41 := u9x0 (d10881 v h) b29 (neg2 b34) (neg2 b42) (neg2 b7) b85 b49 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b71 : v 71 := u4x1 h.g42.c7570 b6 b78 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b47 : v 47 := u9x0 (d10882 v h) b76 (neg2 b71) b35 b29 b40 b43 b49 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b54 : v 54 := u5x2 h.g24.c4116 (neg2 b71) b43 b61 b49
  have b56 : ¬ v 56 := u5x2 h.g24.c4125 (neg2 b71) b43 b61 b49
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  exact u5x5 h.g40.c7348 (neg2 b62) b40 b33 (neg2 b82) b90

theorem d10884 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 62 ∨ v 76 ∨ ¬ v 71 ∨ v 90 ∨ v 35 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b61 : v 61 := u5x3 h.g24.c4134 (neg2 b71) b43 b47 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b91 : ¬ v 91 := u5x0 h.g19.c3496 b35 b56 (neg2 b61) b70
  have b68 : v 68 := u5x4 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57)
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u5x5 h.g36.c6712 (neg2 b57) b4 b76 b39 b90

theorem d10885 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b34 : v 34 := u8x0 (d10878 v h) (neg2 b42) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10879 v h) (neg2 b34) (neg2 b42) (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  have b29 : v 29 := u8x0 (d10883 v h) (neg2 b34) (neg2 b42) (neg2 b7) b85 b49 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b33 : ¬ v 33 := u12x0 (d10884 v h) b62 b76 (neg2 b71) b90 b35 (neg2 b29) (neg2 b34) (neg2 b36) b49 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : v 54 := u5x2 h.g24.c4116 (neg2 b71) b43 b61 b49
  exact u4x4 h.g47.c8292 (neg2 b54) b35 b82 b49

theorem d10886 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b42 : ¬ v 42 := u7x0 (d10885 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b41 : v 41 := u10x3 (d10814 v h) b29 (neg2 b7) b34 (neg2 b36) b85 b42 b49 b70 (neg2 b48)
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b54 : ¬ v 54 := u4x0 h.g43.c7807 b34 (neg2 b83) b89
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b71 : ¬ v 71 := u5x0 h.g4.c526 b1 b54 (neg2 b57) b68
  have b3 : v 3 := u4x0 h.g32.c5788 b71 b78 b85
  have b45 : ¬ v 45 := u4x1 h.g1.c119 (neg2 b3) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x1 h.g0.c98 (neg2 b3) (neg2 b6) (neg2 b41)
  have b62 : ¬ v 62 := u4x2 h.g20.c3597 b38 b40 b42
  have b87 : ¬ v 87 := u5x0 h.g22.c3889 b38 b40 b63 b70
  have b80 : ¬ v 80 := u5x0 h.g25.c4377 b45 b47 b62 b49
  have b20 : v 20 := u4x0 h.g42.c7645 b34 (neg2 b83) b87
  have b15 : v 15 := u4x0 h.g27.c4537 b29 b80 b87
  exact u4x4 h.g2.c278 (neg2 b15) (neg2 b36) (neg2 b20) (neg2 b41)

theorem d10887 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 89 ∨ v 34 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b78 : ¬ v 78 := u5x3 h.g29.c4767 (neg2 b57) b1 b76 b43
  have b83 : v 83 := u5x3 h.g29.c4764 (neg2 b57) b1 b76 b43
  have b69 : v 69 := u5x4 h.g17.c3277 (neg2 b83) b34 b55 b62
  have b68 : ¬ v 68 := u4x3 h.g17.c3284 (neg2 b83) b34 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b71 : ¬ v 71 := u5x0 h.g4.c526 b1 b54 (neg2 b57) b68
  exact u4x4 h.g34.c6436 b4 b71 b78 b85

theorem d10888 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 40 ∨ v 47 ∨ v 42 ∨ ¬ v 7 ∨ v 43 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u5x0 (d10527 v h) b43 (neg2 b71) b42 b49
  have b61 : v 61 := u5x3 h.g24.c4134 (neg2 b71) b43 b47 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u4x4 h.g40.c7326 (neg2 b61) b33 b40 b47

theorem d10889 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 60 ∨ v 46 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 57 ∨ v 34 ∨ v 42 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b32 : ¬ v 32 := u7x0 (d10876 v h) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b83 : ¬ v 83 := u5x0 h.g17.c3279 b34 b55 b62 b35
  have b25 : v 25 := u5x1 h.g36.c6807 (neg2 b60) b32 b83 b46
  have b4 : v 4 := u5x1 h.g36.c6726 (neg2 b57) b32 b83 b46
  exact u4x4 h.g0.c60 (neg2 b4) (neg2 b25) (neg2 b7) (neg2 b28)

theorem d10890 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d10885 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b29 : v 29 := u9x0 (d10886 v h) (neg2 b6) b34 (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b41 : v 41 := u11x0 (d10887 v h) (neg2 b29) (neg2 b6) b89 b34 b42 b85 (neg2 b36) b49 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b71 : ¬ v 71 := u8x0 (d10888 v h) b40 b47 b42 (neg2 b7) b43 b49 (neg2 b5)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b33 : ¬ v 33 := u13x0 (d10889 v h) (neg2 b60) b46 b71 (neg2 b29) (neg2 b57) b34 b42 (neg2 b7) b85 (neg2 b36) b49 (neg2 b5)
  have b81 : ¬ v 81 := u5x2 (d9576 v h) b47 b46 b40 b33
  have b74 : ¬ v 74 := u5x1 (d9623 v h) b47 b40 b46 b33
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10891 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 42 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  exact u5x5 h.g25.c4305 (neg2 b78) b43 b55 b62 b49

theorem d10892 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 90 ∨ v 33 ∨ ¬ v 78 ∨ v 83 ∨ v 42 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b62 : ¬ v 62 := u5x0 h.g40.c7345 b40 b33 b83 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b55 : v 55 := u5x2 h.g25.c4305 (neg2 b78) b43 b62 b49
  exact u4x4 h.g47.c8307 (neg2 b55) b42 b75 b49

theorem d10893 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u7x0 (d10885 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10890 v h) b34 (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b35 : v 35 := u5x0 (d10891 v h) (neg2 b78) b42 b43 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b32 : ¬ v 32 := u7x0 (d10535 v h) (neg2 b35) (neg2 b7) b71 b85 (neg2 b36) (neg2 b29)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b40 : v 40 := u8x0 (d10892 v h) b90 b33 (neg2 b78) b83 b42 b43 b49
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b4 : v 4 := u5x1 h.g36.c6724 (neg2 b57) b32 b83 b90
  have b39 : v 39 := u4x1 h.g37.c6865 (neg2 b62) b32 b90
  exact u4x4 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5) (neg2 b40)

theorem d10894 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 34 ∨ v 42 ∨ ¬ v 7 ∨ v 85 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b71 : ¬ v 71 := u5x2 (d10527 v h) b35 b43 b42 b49
  have b78 : ¬ v 78 := u5x1 (d10891 v h) b35 b42 b43 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4296 b49 b47 b61
  have b69 : v 69 := u11x1 (d10711 v h) b62 b61 b55 (neg2 b7) (neg2 b6) b71 b85 b49 (neg2 b5) (neg2 b48)
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  exact u6x6 (d10680 v h) (neg2 b4) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)

theorem d10895 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ v 42 ∨ v 85 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u5x2 (d10527 v h) b35 b43 b42 b49
  have b78 : ¬ v 78 := u5x1 (d10891 v h) b35 b42 b43 b49
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d10896 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 62 ∨ v 63 ∨ ¬ v 71 ∨ v 33 ∨ v 29 ∨ v 6 ∨ v 42 ∨ v 43 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  exact u5x5 h.g4.c529 (neg2 b71) b1 b54 b6 b68

theorem d10897 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 71 ∨ v 33 ∨ v 29 ∨ v 6 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  exact u5x5 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6 b68

theorem d10898 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 71 ∨ v 33 ∨ v 29 ∨ v 6 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u5x4 h.g4.c530 (neg2 b71) b1 b54 b6
  have b61 : v 61 := u5x3 h.g24.c4116 (neg2 b71) b43 b54 b49
  exact u4x4 h.g15.c3055 b29 b33 (neg2 b61) b64

theorem d10899 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 69 ∨ ¬ v 82 ∨ ¬ v 83 ∨ v 41 ∨ v 89 ∨ v 33 ∨ ¬ v 35 ∨ v 6 ∨ ¬ v 34 ∨ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b91 : ¬ v 91 := u5x0 h.g22.c3985 b42 b56 b41 b70
  have b77 : v 77 := u4x2 h.g45.c8008 (neg2 b69) b41 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b34) (neg2 b28) (neg2 b35)
  have b88 : v 88 := u4x3 h.g39.c7186 b26 b33 (neg2 b82)
  have b22 : v 22 := u4x0 h.g12.c2410 b26 b27 b64
  exact u7x7 (d10075 v h) (neg2 b88) b56 b27 (neg2 b22) b41 (neg2 b36) b70

theorem d10900 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 29 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u7x0 (d10885 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u7x0 (d10893 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10894 v h) (neg2 b34) b42 (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  have b33 : ¬ v 33 := u10x0 (d10850 v h) b6 (neg2 b7) b29 (neg2 b34) b85 b42 b49 b70 (neg2 b48)
  have b35 : v 35 := u6x0 (d10895 v h) b6 b42 b85 b43 b49
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b47 : v 47 := u11x0 (d10829 v h) b62 b63 (neg2 b71) b6 (neg2 b7) b29 b42 b49 (neg2 b5) b70
  have b40 : v 40 := u10x0 (d10896 v h) b62 b63 (neg2 b71) b33 b29 b6 b42 b43 b70
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b57 : v 57 := u7x0 (d10897 v h) (neg2 b71) b33 b29 b6 b43 b49
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b54 : v 54 := u7x0 (d10898 v h) (neg2 b71) b33 b29 b6 b43 b49
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  have b56 : v 56 := u16x0 (d10899 v h) (neg2 b69) (neg2 b82) (neg2 b83) b41 b89 b33 (neg2 b35) b6 (neg2 b34) b42 (neg2 b7) (neg2 b36) b49 (neg2 b5) b70
  have b77 : ¬ v 77 := u4x2 h.g47.c8343 (neg2 b56) b49 b42
  have b61 : v 61 := u5x3 h.g24.c4125 (neg2 b71) b43 (neg2 b56) b49
  have b90 : ¬ v 90 := u4x3 h.g45.c8009 (neg2 b69) b41 b77
  exact u5x5 h.g40.c7303 (neg2 b61) b33 b76 (neg2 b82) b90

theorem d10901 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d10885 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u7x0 (d10893 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10894 v h) (neg2 b34) b42 (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10900 v h) b29 (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b57 : ¬ v 57 := u5x0 h.g29.c4782 b1 b29 b83 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4596 b1 b29 (neg2 b78) b43
  exact u4x4 h.g22.c4008 b43 b50 b57 b49

theorem d10902 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 62 ∨ v 63 ∨ ¬ v 71 ∨ v 41 ∨ v 33 ∨ ¬ v 29 ∨ v 6 ∨ v 42 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b54 : ¬ v 54 := u5x0 h.g35.c6625 b32 b75 b82 b89
  exact u5x5 h.g4.c529 (neg2 b71) b1 b54 b6 b68

theorem d10903 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 71 ∨ v 41 ∨ v 33 ∨ v 6 ∨ v 42 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b91 : ¬ v 91 := u5x0 h.g22.c3985 b42 b56 b41 b70
  have b68 : v 68 := u5x4 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6
  have b82 : v 82 := u5x3 h.g27.c4584 (neg2 b50) b1 (neg2 b71) b43
  exact u4x4 h.g41.c7510 (neg2 b68) b33 (neg2 b82) b91

theorem d10904 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 57 ∨ v 76 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u5x5 h.g36.c6714 (neg2 b57) b4 b76 b39 b46

theorem d10905 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b42 : ¬ v 42 := u7x0 (d10885 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u7x0 (d10893 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u9x0 (d10894 v h) (neg2 b34) b42 (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  have b35 : v 35 := u6x0 (d10895 v h) b6 b42 b85 b43 b49
  have b29 : v 29 := u7x0 (d10901 v h) (neg2 b7) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b78 : ¬ v 78 := u6x3 (d10538 v h) (neg2 b71) b43 b41 b49 b70
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b40 : v 40 := u11x0 (d10902 v h) b62 b63 (neg2 b71) b41 b33 (neg2 b29) b6 b42 (neg2 b36) b70
  have b57 : v 57 := u9x0 (d10903 v h) (neg2 b71) b41 b33 b6 b42 b43 b49 b70
  have b32 : ¬ v 32 := u9x0 (d10904 v h) (neg2 b57) b76 (neg2 b29) (neg2 b35) (neg2 b34) (neg2 b7) (neg2 b36) (neg2 b48)
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b54 : ¬ v 54 := u4x0 h.g36.c6649 b32 b39 b89
  have b68 : v 68 := u5x4 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57)
  have b61 : v 61 := u5x3 h.g24.c4116 (neg2 b71) b43 b54 b49
  exact u4x4 h.g16.c3137 b32 b33 (neg2 b61) (neg2 b68)

theorem d10906 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 34 ∨ ¬ v 42 ∨ v 47 ∨ v 7 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b35 : v 35 := u4x1 h.g46.c8076 b7 b78 b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  exact u4x4 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35) (neg2 b42)

theorem d10907 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u8x0 (d10906 v h) b34 (neg2 b42) b47 b7 b43 b49 b70
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b50 : ¬ v 50 := u5x2 h.g6.c726 (neg2 b78) b1 (neg2 b57) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b83 : v 83 := u5x3 h.g48.c8373 (neg2 b57) b7 b35 b49
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b60 : v 60 := u4x2 h.g24.c4107 b46 b47 b49
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b32 : ¬ v 32 := u7x0 (d10876 v h) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)
  have b64 : ¬ v 64 := u5x0 h.g30.c4956 b1 b77 (neg2 b78) b43
  have b53 : v 53 := u4x1 h.g16.c3123 b32 b34 b35
  have b22 : v 22 := u4x0 h.g12.c2389 b50 (neg2 b60) b64
  have b27 : v 27 := u5x1 h.g43.c7780 (neg2 b53) b34 (neg2 b83) b89
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d10908 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 33 ∨ ¬ v 42 ∨ v 47 ∨ v 7 ∨ ¬ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b61 : v 61 := u5x3 h.g24.c4134 (neg2 b71) b43 b47 b49
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  have b35 : v 35 := u4x1 h.g46.c8076 b7 b78 b49
  have b82 : ¬ v 82 := u4x2 h.g40.c7323 (neg2 b61) b33 b47
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  exact u4x4 h.g28.c4701 (neg2 b54) b29 b82 b43

theorem d10909 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u8x0 (d10907 v h) (neg2 b42) (neg2 b6) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b71 : ¬ v 71 := u8x0 (d10908 v h) b33 (neg2 b42) b47 b7 (neg2 b36) b43 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b29 : v 29 := u5x2 h.g29.c4785 (neg2 b57) b1 (neg2 b78) b43
  have b76 : v 76 := u5x2 h.g29.c4767 (neg2 b57) b1 (neg2 b78) b43
  have b41 : v 41 := u4x1 h.g21.c3778 (neg2 b76) (neg2 b55) b68
  exact u4x4 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34) (neg2 b41)

theorem d10910 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 42 ∨ ¬ v 6 ∨ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b29 : ¬ v 29 := u4x0 h.g3.c382 (neg2 b36) (neg2 b33) (neg2 b40)
  have b55 : v 55 := u13x0 (d10823 v h) (neg2 b33) b29 b7 b63 (neg2 b6) b34 b41 (neg2 b36) b42 b49 b70 (neg2 b48)
  exact u4x4 h.g21.c3779 (neg2 b76) b41 (neg2 b55) (neg2 b69)

theorem d10911 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b42 : ¬ v 42 := u7x0 (d10909 v h) (neg2 b6) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b35 : v 35 := u4x1 h.g46.c8082 b7 b42 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b61 : v 61 := u5x3 h.g24.c4134 (neg2 b71) b43 b47 b49
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  have b34 : v 34 := u8x0 (d10910 v h) b42 (neg2 b6) b7 (neg2 b36) b49 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b82 : ¬ v 82 := u4x2 h.g40.c7323 (neg2 b61) b33 b47
  have b40 : v 40 := u4x2 h.g40.c7326 (neg2 b61) b33 b47
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b88 : ¬ v 88 := u5x0 h.g7.c982 b4 b56 b63 b70
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b27 : v 27 := u4x0 h.g43.c7666 (neg2 b76) b41 b88
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  exact u4x4 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b28) (neg2 b35)

theorem d10912 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ v 6 ∨ v 7 ∨ v 85 ∨ ¬ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b50 : ¬ v 50 := u5x2 h.g6.c729 (neg2 b78) b1 b6 b7
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  exact u5x5 h.g48.c8373 (neg2 b57) b7 b35 b83 b49

theorem d10913 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 29 ∨ v 6 ∨ v 7 ∨ v 85 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7582 b6 (neg2 b83) b85
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b84 : ¬ v 84 := u5x3 h.g48.c8358 (neg2 b57) b7 b76 b49
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b61 : v 61 := u5x3 h.g24.c4134 (neg2 b71) b43 b47 b49
  have b64 : ¬ v 64 := u5x0 h.g30.c4962 b1 (neg2 b71) b84 b43
  exact u4x4 h.g15.c3046 b29 (neg2 b54) (neg2 b61) b64

theorem d10914 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 29 ∨ ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10911 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u8x0 (d10912 v h) (neg2 b42) b6 b7 b85 (neg2 b36) b43 b49
  have b47 : v 47 := u7x0 (d10913 v h) b29 b6 b7 b85 b43 b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b57 : v 57 := u7x0 (d10897 v h) (neg2 b71) b33 b29 b6 b43 b49
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8076 b7 b78 b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b84 : ¬ v 84 := u5x3 h.g48.c8358 (neg2 b57) b7 b76 b49
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b64 : ¬ v 64 := u5x0 h.g30.c4962 b1 (neg2 b71) b84 b43
  have b68 : ¬ v 68 := u5x0 h.g30.c5061 b29 b77 b84 b43
  have b75 : v 75 := u5x2 h.g44.c7816 (neg2 b55) b41 (neg2 b83) b89
  have b61 : ¬ v 61 := u4x2 h.g15.c3046 b29 (neg2 b54) b64
  have b40 : v 40 := u4x1 h.g21.c3760 (neg2 b75) b41 b68
  have b12 : v 12 := u4x1 h.g9.c1297 (neg2 b75) b61 b68
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b13 : ¬ v 13 := u4x2 h.g2.c229 (neg2 b12) (neg2 b47) (neg2 b48)
  exact u4x4 h.g8.c1096 b8 b50 b13 b64

theorem d10915 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10911 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u8x0 (d10912 v h) (neg2 b42) b6 b7 b85 (neg2 b36) b43 b49
  have b71 : ¬ v 71 := u8x0 (d10914 v h) b29 (neg2 b42) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b35 : v 35 := u4x1 (d10388 v h) (neg2 b78) b43 b29
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d10916 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u6x0 (d10911 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b34 : v 34 := u8x0 (d10912 v h) (neg2 b42) b6 b7 b85 (neg2 b36) b43 b49
  have b29 : v 29 := u7x0 (d10915 v h) (neg2 b42) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u6x6 (d10538 v h) (neg2 b71) b43 b41 (neg2 b78) b49 b70

theorem d10917 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u6x0 (d10905 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10911 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b42 : ¬ v 42 := u6x0 (d10916 v h) b85 (neg2 b36) b49 b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b50 : ¬ v 50 := u5x2 h.g4.c540 (neg2 b71) b1 b6 b7
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  exact u5x5 h.g48.c8361 (neg2 b57) b7 b76 b42 b49

theorem d10918 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b50 : ¬ v 50 := u5x2 h.g7.c913 (neg2 b85) b1 (neg2 b57) b70
  have b56 : v 56 := u5x2 h.g7.c904 (neg2 b85) b1 (neg2 b57) b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b76 : v 76 := u5x2 h.g29.c4763 (neg2 b57) b1 b83 (neg2 b85)
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b69 : ¬ v 69 := u4x3 h.g21.c3788 (neg2 b76) b41 b40
  have b4 : ¬ v 4 := u8x0 (d10673 v h) (neg2 b33) (neg2 b68) (neg2 b7) (neg2 b6) (neg2 b42) (neg2 b5) (neg2 b48)
  have b81 : ¬ v 81 := u5x0 h.g6.c796 b4 b55 (neg2 b57) b69
  have b74 : ¬ v 74 := u5x2 h.g36.c6715 (neg2 b57) b4 b83 b90
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10919 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b56 : v 56 := u5x2 h.g7.c904 (neg2 b85) b1 (neg2 b57) b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b34 : v 34 := u8x0 (d10918 v h) (neg2 b42) (neg2 b6) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  exact u5x5 (d9269 v h) b33 b40 (neg2 b82) b91 b62

theorem d10920 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b56 : v 56 := u5x2 h.g7.c904 (neg2 b85) b1 (neg2 b57) b70
  have b42 : ¬ v 42 := u7x0 (d10919 v h) (neg2 b6) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x2 h.g47.c8343 (neg2 b56) b49 b42
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b82 : ¬ v 82 := u5x3 h.g40.c7314 (neg2 b61) b33 (neg2 b75) b47
  have b89 : ¬ v 89 := u7x0 (d10834 v h) (neg2 b7) b34 b42 b49 (neg2 b5) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b83 : v 83 := u5x3 h.g40.c7309 (neg2 b61) b33 (neg2 b75) b90
  have b68 : ¬ v 68 := u5x4 h.g17.c3299 (neg2 b83) b34 b33 (neg2 b61)
  have b40 : v 40 := u4x2 h.g40.c7326 (neg2 b61) b33 b47
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b69 : v 69 := u4x3 h.g17.c3301 (neg2 b83) b34 b33
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b74 : ¬ v 74 := u5x0 h.g5.c607 b4 b54 (neg2 b57) b68
  have b81 : ¬ v 81 := u5x3 h.g36.c6709 (neg2 b57) b4 b76 b90
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10921 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 68 ∨ ¬ v 41 ∨ v 84 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b45 : ¬ v 45 := u4x1 h.g4.c434 (neg2 b38) (neg2 b41) (neg2 b48)
  exact u4x4 h.g34.c6375 (neg2 b68) b31 b84 b45

theorem d10922 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 35 ∨ ¬ v 29 ∨ v 34 ∨ v 40 ∨ v 6 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b54 : ¬ v 54 := u4x0 h.g43.c7807 b34 (neg2 b83) b89
  have b41 : v 41 := u7x3 (d10573 v h) b34 (neg2 b83) b35 (neg2 b36) (neg2 b29) b70
  have b68 : v 68 := u5x4 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57)
  have b38 : ¬ v 38 := u7x0 (d10921 v h) (neg2 b68) (neg2 b41) b84 (neg2 b29) (neg2 b36) (neg2 b48)
  have b87 : ¬ v 87 := u5x0 h.g22.c3889 b38 b40 b63 b70
  have b75 : v 75 := u4x2 h.g33.c6010 (neg2 b55) b38 b89
  have b20 : v 20 := u4x0 h.g42.c7645 b34 (neg2 b83) b87
  have b19 : v 19 := u4x0 h.g39.c7150 (neg2 b75) (neg2 b82) b87
  have b62 : ¬ v 62 := u4x0 h.g40.c7342 b40 (neg2 b75) b90
  have b47 : ¬ v 47 := u4x1 h.g2.c313 (neg2 b19) (neg2 b20) (neg2 b48)
  exact u4x4 h.g26.c4431 (neg2 b82) b47 b62 b49

theorem d10923 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 47 ∨ v 69 ∨ v 83 ∨ v 55 ∨ v 90 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : ¬ v 74 := u5x2 h.g36.c6715 (neg2 b57) b4 b83 b90
  have b81 : ¬ v 81 := u5x0 h.g6.c799 b4 b55 b6 b69
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10924 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 69 ∨ v 83 ∨ v 55 ∨ v 90 ∨ ¬ v 33 ∨ ¬ v 82 ∨ ¬ v 42 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b4 : v 4 := u11x0 (d10923 v h) b47 b69 b83 b55 b90 (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u4x4 h.g37.c6865 (neg2 b62) b39 b32 b90

theorem d10925 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 47 ∨ v 78 ∨ v 83 ∨ v 90 ∨ v 71 ∨ ¬ v 33 ∨ ¬ v 57 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : v 32 := u5x2 h.g36.c6724 (neg2 b57) b4 b83 b90
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  exact u4x4 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b33) (neg2 b47)

theorem d10926 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 71 ∨ v 34 ∨ ¬ v 42 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b78 : ¬ v 78 := u6x2 (d10874 v h) (neg2 b56) b90 b40 b43 b49
  have b76 : v 76 := u5x2 h.g29.c4763 (neg2 b57) b1 b83 (neg2 b85)
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b69 : ¬ v 69 := u4x3 h.g21.c3788 (neg2 b76) b41 b40
  have b47 : v 47 := u13x0 (d10924 v h) b69 b83 b55 b90 (neg2 b33) (neg2 b82) (neg2 b42) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)
  have b4 : v 4 := u8x0 (d10925 v h) (neg2 b47) b78 b83 b90 b71 (neg2 b33) (neg2 b57)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u4x4 h.g37.c7029 (neg2 b68) b32 b39 b46

theorem d10927 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 78 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b45 : ¬ v 45 := u4x1 h.g4.c434 (neg2 b38) (neg2 b41) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d10928 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 34 ∨ v 89 ∨ ¬ v 42 ∨ ¬ v 57 ∨ ¬ v 56 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b75 : ¬ v 75 := u5x2 h.g40.c7341 (neg2 b62) b40 (neg2 b82) b47
  have b78 : ¬ v 78 := u5x3 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b38 : ¬ v 38 := u8x0 (d10927 v h) b78 (neg2 b41) (neg2 b29) (neg2 b42) (neg2 b7) (neg2 b36) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g33.c6010 b38 b75 b89
  have b69 : ¬ v 69 := u4x3 h.g20.c3596 b38 b40 (neg2 b62)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  exact u13x13 (d10924 v h) b47 b69 b83 b55 b90 (neg2 b33) (neg2 b82) (neg2 b42) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)

theorem d10929 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 47 ∨ ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 56 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u4x4 h.g36.c6705 (neg2 b56) b46 b32 b39

theorem d10930 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 83 ∨ v 4 ∨ ¬ v 47 ∨ v 71 ∨ ¬ v 33 ∨ v 34 ∨ ¬ v 57 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  exact u8x8 (d10925 v h) b4 (neg2 b47) b78 b83 b90 b71 (neg2 b33) (neg2 b57)

theorem d10931 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 47 ∨ v 71 ∨ v 34 ∨ ¬ v 42 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b4 : ¬ v 4 := u7x0 (d10929 v h) (neg2 b47) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b5)
  have b41 : v 41 := u12x0 (d10926 v h) b71 b34 (neg2 b42) b6 (neg2 b7) (neg2 b85) (neg2 b36) b43 b49 (neg2 b5) b70
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b76 : v 76 := u5x2 h.g29.c4763 (neg2 b57) b1 b83 (neg2 b85)
  have b78 : v 78 := u9x0 (d10930 v h) b83 b4 (neg2 b47) b71 (neg2 b33) b34 (neg2 b57) b6
  have b90 : v 90 := u6x1 (d10874 v h) (neg2 b56) (neg2 b78) b40 b43 b49
  have b54 : v 54 := u13x0 (d10877 v h) (neg2 b76) (neg2 b78) (neg2 b41) b6 b34 (neg2 b42) (neg2 b7) (neg2 b36) b43 b49 (neg2 b5) b70
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d10932 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10920 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b71 : ¬ v 71 := u10x0 (d10922 v h) b35 (neg2 b29) b34 b40 b6 (neg2 b36) b49 b70 (neg2 b48)
  have b41 : v 41 := u12x0 (d10926 v h) b71 b34 (neg2 b42) b6 (neg2 b7) (neg2 b85) (neg2 b36) b43 b49 (neg2 b5) b70
  have b47 : v 47 := u16x0 (d10928 v h) (neg2 b41) (neg2 b29) b34 b89 (neg2 b42) (neg2 b57) (neg2 b56) b6 (neg2 b7) (neg2 b85) (neg2 b36) b43 b49 (neg2 b5) (neg2 b48)
  have b4 : ¬ v 4 := u7x0 (d10929 v h) (neg2 b47) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b5)
  have b83 : v 83 := u13x0 (d10931 v h) (neg2 b47) b71 b34 (neg2 b42) b6 (neg2 b7) (neg2 b85) (neg2 b36) b43 b49 (neg2 b5) b70
  have b90 : ¬ v 90 := u4x3 h.g42.c7592 b6 b34 (neg2 b83)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b78 : ¬ v 78 := u6x2 (d10874 v h) (neg2 b56) b90 b40 b43 b49
  have b38 : ¬ v 38 := u8x0 (d10927 v h) b78 (neg2 b41) (neg2 b29) (neg2 b42) (neg2 b7) (neg2 b36) (neg2 b48)
  have b88 : ¬ v 88 := u4x3 h.g34.c6437 b4 b71 b78
  have b75 : v 75 := u4x2 h.g33.c6010 (neg2 b55) b38 b89
  have b27 : v 27 := u4x0 h.g43.c7672 b34 (neg2 b83) b88
  have b26 : v 26 := u4x0 h.g39.c7177 (neg2 b75) (neg2 b82) b88
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d10933 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 ∨ ¬ v 34 ∨ v 40 ∨ v 6 ∨ ¬ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b33 : v 33 := u5x2 h.g18.c3349 (neg2 b85) b29 b63 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3340 (neg2 b85) b29 b63 b70
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g5.c664 b6 b54 b68
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  exact u4x4 h.g40.c7335 (neg2 b62) b40 b76 b47

theorem d10934 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 47 ∨ ¬ v 5 ∨ v 69 ∨ v 90 ∨ ¬ v 33 ∨ ¬ v 82 ∨ ¬ v 42 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : v 83 := u13x2 (d10924 v h) b47 b69 b55 b90 (neg2 b33) (neg2 b82) (neg2 b42) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d10935 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 90 ∨ v 41 ∨ ¬ v 82 ∨ ¬ v 34 ∨ v 89 ∨ ¬ v 42 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b69 : ¬ v 69 := u5x4 h.g21.c3785 (neg2 b76) b41 b40 (neg2 b62)
  have b55 : ¬ v 55 := u4x0 h.g44.c7828 b41 (neg2 b76) b89
  exact u12x12 (d10934 v h) b55 b47 (neg2 b5) b69 b90 (neg2 b33) (neg2 b82) (neg2 b42) (neg2 b57) b6 (neg2 b7) b49

theorem d10936 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u7x0 (d10932 v h) (neg2 b42) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10920 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b29 : v 29 := u9x0 (d10933 v h) b35 (neg2 b34) b40 b6 (neg2 b85) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b33 : ¬ v 33 := u13x0 (d10935 v h) b90 b41 (neg2 b82) (neg2 b34) b89 (neg2 b42) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  exact u4x4 h.g17.c3270 (neg2 b82) b33 b62 b35

theorem d10937 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10920 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : v 35 := u7x0 (d10936 v h) (neg2 b42) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g18.c3349 (neg2 b85) b29 b33 b63 b70

theorem d10938 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 90 ∨ v 33 ∨ ¬ v 75 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  exact u4x4 h.g40.c7324 (neg2 b61) b33 b40 b90

theorem d10939 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 47 ∨ v 68 ∨ v 76 ∨ v 54 ∨ v 90 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b74 : ¬ v 74 := u5x0 h.g5.c610 b4 b54 b6 b68
  have b81 : ¬ v 81 := u5x3 h.g36.c6709 (neg2 b57) b4 b76 b90
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d10940 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 68 ∨ v 76 ∨ v 54 ∨ ¬ v 40 ∨ v 90 ∨ ¬ v 75 ∨ ¬ v 35 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b4 : v 4 := u11x0 (d10939 v h) b47 b68 b76 b54 b90 (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  exact u4x4 h.g37.c6838 (neg2 b61) b32 b39 b90

theorem d10941 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 47 ∨ v 64 ∨ ¬ v 40 ∨ v 50 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b13 : ¬ v 13 := u4x2 h.g2.c229 (neg2 b12) (neg2 b47) (neg2 b48)
  exact u4x4 h.g8.c1096 b8 b50 b13 b64

theorem d10942 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u6x0 (d10937 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10920 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b40 : v 40 := u5x0 (d10938 v h) b90 b33 (neg2 b75) b42
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b29 : v 29 := u5x1 h.g18.c3349 (neg2 b85) b33 b63 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b83 : v 83 := u5x3 h.g29.c4763 (neg2 b57) b1 b76 (neg2 b85)
  have b68 : ¬ v 68 := u5x4 h.g17.c3296 (neg2 b83) b34 b33 b62
  have b69 : v 69 := u5x4 h.g17.c3295 (neg2 b83) b34 b33 b62
  have b64 : ¬ v 64 := u5x4 h.g6.c848 (neg2 b83) b6 b55 b62
  have b91 : v 91 := u5x4 h.g45.c8023 (neg2 b69) b41 b34 (neg2 b83)
  have b47 : v 47 := u13x0 (d10940 v h) b68 b76 b54 (neg2 b40) b90 (neg2 b75) (neg2 b35) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)
  have b12 : ¬ v 12 := u7x0 (d10941 v h) (neg2 b47) b64 (neg2 b40) b50 (neg2 b36) (neg2 b48)
  have b8 : v 8 := u5x1 h.g9.c1567 (neg2 b85) b12 b63 b70
  have b14 : v 14 := u4x1 h.g10.c1731 (neg2 b91) b12 b63
  exact u4x4 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14) (neg2 b35)

theorem d10943 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10920 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b42 : ¬ v 42 := u6x0 (d10937 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b40 : v 40 := u5x0 (d10938 v h) b90 b33 (neg2 b75) b42
  have b41 : v 41 := u7x0 (d10942 v h) b34 (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b83 : v 83 := u5x3 h.g40.c7309 (neg2 b61) b33 (neg2 b75) b90
  have b68 : ¬ v 68 := u5x4 h.g17.c3299 (neg2 b83) b34 b33 (neg2 b61)
  have b54 : ¬ v 54 := u4x0 h.g43.c7807 b34 (neg2 b83) b89
  have b76 : ¬ v 76 := u4x0 h.g5.c664 b6 b54 b68
  exact u13x13 (d10940 v h) b47 b68 b76 b54 (neg2 b40) b90 (neg2 b75) (neg2 b35) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)

theorem d10944 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 82 ∨ ¬ v 83 ∨ ¬ v 34 ∨ v 89 ∨ ¬ v 29 ∨ v 77 ∨ v 42 ∨ v 6 ∨ ¬ v 36 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u4x4 h.g38.c7038 (neg2 b69) b39 b77 b46

theorem d10945 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 34 ∨ v 89 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 57 ∨ ¬ v 56 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b40 : v 40 := u4x1 h.g21.c3762 (neg2 b75) b41 b42
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b77 : ¬ v 77 := u4x2 h.g47.c8343 (neg2 b56) b49 b42
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b82 : ¬ v 82 := u4x2 h.g40.c7323 (neg2 b61) b33 b47
  have b71 : ¬ v 71 := u5x2 h.g28.c4745 (neg2 b56) b43 b82 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7574 b6 b71 (neg2 b83)
  have b76 : ¬ v 76 := u11x0 (d10944 v h) b82 (neg2 b83) (neg2 b34) b89 (neg2 b29) b77 b42 b6 (neg2 b36) (neg2 b48)
  have b32 : ¬ v 32 := u9x0 (d10904 v h) (neg2 b57) b76 (neg2 b29) (neg2 b35) (neg2 b34) (neg2 b7) (neg2 b36) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g35.c6643 b32 b82 b89
  have b68 : ¬ v 68 := u4x3 h.g16.c3137 b32 b33 (neg2 b61)
  exact u13x13 (d10940 v h) b47 b68 b76 b54 (neg2 b40) b90 (neg2 b75) (neg2 b35) (neg2 b57) b6 (neg2 b7) b49 (neg2 b5)

theorem d10946 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 78 ∨ v 90 ∨ v 71 ∨ v 83 ∨ ¬ v 34 ∨ ¬ v 57 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b32 : v 32 := u5x2 h.g36.c6724 (neg2 b57) b4 b83 b90
  exact u4x4 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34) (neg2 b48)

theorem d10947 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 62 ∨ v 90 ∨ v 71 ∨ v 83 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b4 : v 4 := u8x0 (d10946 v h) b78 b90 b71 b83 (neg2 b34) (neg2 b57) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  exact u7x7 (d9766 v h) (neg2 b62) b32 b42 b49 b39 b78 b6

theorem d10948 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 55 ∨ ¬ v 76 ∨ ¬ v 47 ∨ ¬ v 40 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 35 ∨ v 77 ∨ v 63 ∨ v 6 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4955 b1 b77 (neg2 b78) (neg2 b85)
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b12 : ¬ v 12 := u7x0 (d10941 v h) (neg2 b47) b64 (neg2 b40) b50 (neg2 b36) (neg2 b48)
  have b8 : v 8 := u5x1 h.g9.c1567 (neg2 b85) b12 b63 b70
  have b14 : ¬ v 14 := u4x2 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b35)
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  exact u4x4 h.g10.c1731 (neg2 b91) b14 b12 b63

theorem d10949 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 56 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u4x4 h.g36.c6705 (neg2 b56) b46 b32 b39

theorem d10950 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 4 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 29 ∨ ¬ v 35 ∨ v 77 ∨ v 42 ∨ v 63 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 43 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b76 : v 76 := u5x2 h.g29.c4763 (neg2 b57) b1 b83 (neg2 b85)
  have b71 : ¬ v 71 := u5x2 h.g29.c4773 (neg2 b57) b1 b83 b43
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g42.c7586 b6 (neg2 b76) b41
  have b78 : ¬ v 78 := u15x0 (d10948 v h) b55 (neg2 b76) (neg2 b47) (neg2 b40) b41 (neg2 b29) (neg2 b35) b77 b63 b6 (neg2 b85) (neg2 b36) b70 (neg2 b48)
  exact u8x8 (d10946 v h) b4 b78 b90 b71 b83 (neg2 b34) (neg2 b57) (neg2 b48)

theorem d10951 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 83 ∨ ¬ v 47 ∨ ¬ v 40 ∨ v 41 ∨ ¬ v 29 ∨ ¬ v 35 ∨ v 42 ∨ v 63 ∨ v 6 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b12 : ¬ v 12 := u7x0 (d10941 v h) (neg2 b47) b64 (neg2 b40) b50 (neg2 b36) (neg2 b48)
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  have b8 : v 8 := u5x1 h.g9.c1567 (neg2 b85) b12 b63 b70
  have b14 : v 14 := u4x1 h.g10.c1731 (neg2 b91) b12 b63
  exact u4x4 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14) (neg2 b35)

theorem d10952 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10920 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b42 : ¬ v 42 := u6x0 (d10937 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x2 h.g47.c8343 (neg2 b56) b49 b42
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b29 : v 29 := u5x1 h.g18.c3349 (neg2 b85) b33 b63 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b34 : v 34 := u6x0 (d10943 v h) (neg2 b7) (neg2 b36) b49 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b40 : v 40 := u4x1 h.g21.c3762 (neg2 b75) b41 b42
  have b47 : v 47 := u15x0 (d10945 v h) (neg2 b34) b89 (neg2 b29) b42 (neg2 b57) (neg2 b56) b6 (neg2 b7) (neg2 b85) (neg2 b36) b43 b49 (neg2 b5) (neg2 b48)
  have b4 : ¬ v 4 := u7x0 (d10949 v h) (neg2 b47) (neg2 b40) (neg2 b35) (neg2 b56) (neg2 b7) (neg2 b5)
  have b83 : v 83 := u17x0 (d10950 v h) b4 (neg2 b47) (neg2 b40) (neg2 b34) (neg2 b29) (neg2 b35) b77 b42 b63 (neg2 b57) b6 (neg2 b85) (neg2 b36) b43 b70 (neg2 b48)
  have b76 : ¬ v 76 := u14x0 (d10951 v h) (neg2 b83) (neg2 b47) (neg2 b40) b41 (neg2 b29) (neg2 b35) b42 b63 b6 (neg2 b85) (neg2 b36) b70 (neg2 b48)
  have b78 : ¬ v 78 := u5x3 h.g29.c4767 (neg2 b57) b1 b76 b43
  have b32 : ¬ v 32 := u9x0 (d10904 v h) (neg2 b57) b76 (neg2 b29) (neg2 b35) (neg2 b34) (neg2 b7) (neg2 b36) (neg2 b48)
  have b46 : v 46 := u4x3 h.g35.c6456 b4 b32 b78
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b55 : ¬ v 55 := u4x1 h.g20.c3618 b39 b41 b42
  have b90 : v 90 := u5x4 h.g36.c6712 (neg2 b57) b4 b76 b39
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  exact u4x4 h.g45.c8009 (neg2 b69) b41 b77 (neg2 b90)

theorem d10953 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u5x0 (d10952 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b42 : v 42 := u8x1 (d10910 v h) b34 (neg2 b6) b7 (neg2 b36) b49 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b71 : ¬ v 71 := u8x0 (d10906 v h) b34 (neg2 b42) b47 b7 b43 b49 b70
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b75 : v 75 := u5x2 h.g28.c4739 (neg2 b56) b43 (neg2 b78) (neg2 b85)
  have b29 : v 29 := u5x2 h.g29.c4784 (neg2 b57) b1 (neg2 b78) (neg2 b85)
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b40 : v 40 := u4x1 h.g40.c7344 (neg2 b62) (neg2 b75) b47
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d10954 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 57 ∨ v 34 ∨ v 7 ∨ ¬ v 85 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b71 : ¬ v 71 := u5x0 h.g4.c528 b1 b54 (neg2 b57) b7
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d10955 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 57 ∨ v 6 ∨ v 34 ∨ v 7 ∨ ¬ v 85 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b83 : v 83 := u5x3 h.g48.c8373 (neg2 b57) b7 b35 b49
  have b76 : v 76 := u5x2 h.g29.c4766 (neg2 b57) b1 (neg2 b78) (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  exact u4x4 h.g5.c666 (neg2 b76) b6 b54 b7

theorem d10956 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u5x0 (d10952 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10953 v h) b34 (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b29 : v 29 := u8x0 (d10954 v h) (neg2 b57) b34 b7 (neg2 b85) b43 b49 b70
  have b35 : v 35 := u7x0 (d10955 v h) (neg2 b57) b6 b34 b7 (neg2 b85) b49
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b61 : v 61 := u5x3 h.g24.c4125 (neg2 b71) b43 (neg2 b56) b49
  have b82 : v 82 := u5x3 h.g28.c4745 (neg2 b56) b43 (neg2 b71) (neg2 b85)
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b40 : v 40 := u5x1 h.g22.c3935 (neg2 b89) (neg2 b55) b63 (neg2 b69)
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10957 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 41 ∨ v 89 ∨ ¬ v 57 ∨ v 7 ∨ ¬ v 85 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b83 : v 83 := u5x3 h.g48.c8373 (neg2 b57) b7 b35 b49
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b76 : v 76 := u5x2 h.g29.c4766 (neg2 b57) b1 (neg2 b78) (neg2 b85)
  exact u5x5 h.g44.c7825 (neg2 b55) b41 (neg2 b76) (neg2 b83) b89

theorem d10958 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : v 34 := u5x0 (d10956 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d10952 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u7x1 (d10799 v h) (neg2 b6) (neg2 b34) (neg2 b85) b49 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b35 : v 35 := u7x0 (d10957 v h) b41 b89 (neg2 b57) b7 (neg2 b85) b49
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b61 : v 61 := u5x3 h.g24.c4125 (neg2 b71) b43 (neg2 b56) b49
  have b82 : v 82 := u5x3 h.g28.c4745 (neg2 b56) b43 (neg2 b71) (neg2 b85)
  exact u4x4 h.g40.c7323 (neg2 b61) b33 (neg2 b82) b47

theorem d10959 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 63 ∨ ¬ v 57 ∨ v 7 ∨ ¬ v 85 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u5x3 h.g29.c4785 (neg2 b57) b1 b29 b43
  have b54 : ¬ v 54 := u5x2 h.g17.c3340 (neg2 b85) b29 b63 b70
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  exact u5x5 h.g4.c528 (neg2 b71) b1 b54 (neg2 b57) b7

theorem d10960 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 41 ∨ ¬ v 29 ∨ v 63 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x1 h.g22.c3949 (neg2 b89) b41 b70
  have b33 : v 33 := u4x1 h.g18.c3457 (neg2 b89) b63 b70
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d10961 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10917 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d10952 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b34 : v 34 := u5x0 (d10956 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u5x0 (d10958 v h) (neg2 b36) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b29 : v 29 := u8x0 (d10959 v h) b63 (neg2 b57) b7 (neg2 b85) b43 b49 b70
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b35 : v 35 := u7x0 (d10957 v h) b41 b89 (neg2 b57) b7 (neg2 b85) b49
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  exact u4x4 h.g7.c855 (neg2 b83) b6 b55 b7

theorem d10962 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 34 ∨ v 36 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x0 h.g27.c4599 b1 b29 b36 b43
  have b64 : ¬ v 64 := u5x0 h.g30.c4977 b1 b29 b36 b43
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d10963 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 34 ∨ ¬ v 48 ∨ v 36 ∨ v 85 ∨ ¬ v 7 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : v 42 := u9x5 (d10841 v h) (neg2 b6) (neg2 b7) b34 b36 b85 b49 b70 (neg2 b48)
  exact u8x8 (d10869 v h) (neg2 b6) b34 (neg2 b42) (neg2 b7) b85 b49 b70 (neg2 b48)

theorem d10964 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 40 ∨ ¬ v 78 ∨ v 6 ∨ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  exact u5x5 h.g6.c727 (neg2 b78) b1 (neg2 b50) b6 b69

theorem d10965 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 35 ∨ v 40 ∨ ¬ v 78 ∨ v 6 ∨ v 34 ∨ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b62 : v 62 := u5x3 h.g25.c4314 (neg2 b78) b43 (neg2 b56) b49
  have b90 : v 90 := u6x1 (d10874 v h) (neg2 b56) (neg2 b78) b40 b43 b49
  have b84 : ¬ v 84 := u4x3 h.g48.c8349 (neg2 b56) b49 b35
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  exact u5x5 h.g44.c7886 (neg2 b64) b6 b34 b84 (neg2 b90)

theorem d10966 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 40 ∨ ¬ v 78 ∨ v 6 ∨ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b62 : v 62 := u5x3 h.g25.c4305 (neg2 b78) b43 b55 b49
  exact u4x4 h.g19.c3542 b36 b40 (neg2 b62) (neg2 b69)

theorem d10967 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 42 ∨ ¬ v 78 ∨ v 83 ∨ ¬ v 41 ∨ v 6 ∨ v 34 ∨ ¬ v 7 ∨ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b55 : v 55 := u7x0 (d10966 v h) b40 (neg2 b78) b6 b36 b43 b49
  have b75 : v 75 := u5x2 h.g28.c4713 (neg2 b55) b36 (neg2 b78) b43
  have b57 : v 57 := u7x0 (d10964 v h) b40 (neg2 b78) b6 b36 b43 b49
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b50 : ¬ v 50 := u6x0 (d10873 v h) (neg2 b57) b61 (neg2 b78) b40 b43
  have b56 : ¬ v 56 := u9x0 (d10965 v h) b35 b40 (neg2 b78) b6 b34 b36 b43 b49
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b69 : ¬ v 69 := u5x4 h.g21.c3746 (neg2 b75) b40 (neg2 b55) b61
  have b68 : v 68 := u5x4 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b61
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b14 : v 14 := u4x0 h.g46.c8106 b35 (neg2 b84) b49
  have b54 : ¬ v 54 := u5x2 h.g17.c3319 (neg2 b84) b35 b34 b69
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b13 : ¬ v 13 := u4x0 h.g1.c210 (neg2 b41) (neg2 b14) (neg2 b42)
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b22 : v 22 := u4x0 h.g12.c2410 b26 b27 b64
  have b8 : v 8 := u4x0 h.g8.c1096 b50 b13 b64
  exact u4x4 h.g1.c153 (neg2 b8) (neg2 b22) (neg2 b14) (neg2 b28)

theorem d10968 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 6 ∨ v 34 ∨ v 85 ∨ ¬ v 7 ∨ v 36 ∨ v 43 ∨ v 49 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b55 : v 55 := u7x0 (d10966 v h) b40 (neg2 b78) b6 b36 b43 b49
  have b75 : v 75 := u5x2 h.g28.c4713 (neg2 b55) b36 (neg2 b78) b43
  have b35 : v 35 := u12x0 (d10967 v h) (neg2 b42) (neg2 b78) b83 (neg2 b41) b6 b34 (neg2 b7) b36 b43 b49 (neg2 b5)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  exact u5x5 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b61 b68

theorem d10969 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 85 ∨ ¬ v 7 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10963 v h) b34 (neg2 b48) b36 b85 (neg2 b7) b49 b70
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b42 : ¬ v 42 := u10x0 (d10968 v h) b6 b34 b85 (neg2 b7) b36 b43 b49 (neg2 b5) b70
  have b35 : v 35 := u6x0 (d10895 v h) b6 b42 b85 b43 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b40 : v 40 := u8x0 (d10892 v h) b90 b33 (neg2 b78) b83 b42 b43 b49
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u9x9 (d10843 v h) b47 b61 b33 (neg2 b78) b83 b6 b36 b42 b49

theorem d10970 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 48 ∨ ¬ v 7 ∨ v 85 ∨ v 43 ∨ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u9x2 (d10879 v h) (neg2 b6) (neg2 b34) (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)
  exact u9x9 (d10894 v h) (neg2 b6) (neg2 b34) b42 (neg2 b7) b85 b43 b49 (neg2 b5) (neg2 b48)

theorem d10971 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 40 ∨ v 6 ∨ v 85 ∨ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b78 : ¬ v 78 := u7x2 (d10964 v h) b57 b40 b6 b36 b43 b49
  have b71 : ¬ v 71 := u5x2 h.g27.c4590 (neg2 b50) b1 b36 b43
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d10972 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 89 ∨ v 40 ∨ v 6 ∨ ¬ v 34 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b55 : v 55 := u7x0 (d10966 v h) b40 (neg2 b78) b6 b36 b43 b49
  have b75 : v 75 := u5x2 h.g28.c4713 (neg2 b55) b36 (neg2 b78) b43
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b47 : v 47 := u8x0 (d10729 v h) b89 b61 (neg2 b78) b6 b40 b36 b49
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b68 : v 68 := u5x4 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b61
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  exact u4x4 h.g41.c7513 (neg2 b68) b33 b40 b91

theorem d10973 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ ¬ v 7 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b34 : v 34 := u6x0 (d10969 v h) b85 (neg2 b7) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10970 v h) (neg2 b34) (neg2 b48) (neg2 b7) b85 b43 b49 (neg2 b5)
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b89 : ¬ v 89 := u10x0 (d10775 v h) b40 b6 (neg2 b34) b36 b85 (neg2 b42) b49 b70 (neg2 b48)
  have b57 : v 57 := u7x0 (d10971 v h) b40 b6 b85 b36 b43 b49
  have b71 : ¬ v 71 := u5x2 h.g29.c4779 (neg2 b57) b1 b36 b43
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b35 : v 35 := u10x0 (d10972 v h) (neg2 b78) b83 b89 b40 b6 (neg2 b34) b49 b70 (neg2 b48)
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d10974 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 33 ∨ ¬ v 78 ∨ v 83 ∨ v 42 ∨ v 6 ∨ v 36 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b90 : v 90 := u8x1 (d10892 v h) b40 b33 (neg2 b78) b83 b42 b43 b49
  have b56 : ¬ v 56 := u5x2 h.g25.c4314 (neg2 b78) b43 b62 b49
  exact u4x4 h.g8.c1042 (neg2 b90) b6 b56 b70

theorem d10975 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 7 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b34 : v 34 := u6x0 (d10969 v h) b85 (neg2 b7) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u8x0 (d10970 v h) (neg2 b34) (neg2 b48) (neg2 b7) b85 b43 b49 (neg2 b5)
  have b42 : ¬ v 42 := u6x0 (d10973 v h) b85 (neg2 b7) b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b35 : v 35 := u6x0 (d10895 v h) b6 b42 b85 b43 b49
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b40 : v 40 := u10x0 (d10974 v h) b33 (neg2 b78) b83 b42 b6 b36 b43 b49 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  exact u9x9 (d10843 v h) b47 b61 b33 (neg2 b78) b83 b6 b36 b42 b49

theorem d10976 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d10975 v h) (neg2 b7) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b50 : ¬ v 50 := u5x2 h.g7.c913 (neg2 b85) b1 (neg2 b57) b70
  have b40 : v 40 := u5x2 h.g21.c3835 (neg2 b85) b36 b63 b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  exact u4x4 h.g19.c3528 b36 b50 b41 b42

theorem d10977 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 61 ∨ v 69 ∨ v 33 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  exact u4x4 h.g40.c7318 (neg2 b61) b33 b83 b90

theorem d10978 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d10975 v h) (neg2 b7) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u5x0 (d10976 v h) (neg2 b7) b49 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b40 : v 40 := u5x2 h.g21.c3835 (neg2 b85) b36 b63 b70
  have b55 : ¬ v 55 := u5x2 h.g21.c3826 (neg2 b85) b36 b63 b70
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b35 : v 35 := u4x2 h.g48.c8352 (neg2 b56) b49 b42
  have b77 : ¬ v 77 := u5x2 (d9286 v h) b49 b42 b36 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b69 : ¬ v 69 := u4x0 h.g31.c5094 b36 b77 b43
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b61 : v 61 := u4x2 h.g24.c4242 (neg2 b75) b47 b49
  have b83 : ¬ v 83 := u4x0 h.g7.c853 b6 b55 b69
  exact u4x4 h.g40.c7320 (neg2 b61) b33 b83 b47

theorem d10979 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u4x0 (d10978 v h) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b71 : ¬ v 71 := u5x2 h.g29.c4779 (neg2 b57) b1 b36 b43
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b62 : v 62 := u5x3 h.g25.c4323 (neg2 b78) b43 b47 b49
  have b75 : v 75 := u5x2 h.g28.c4713 (neg2 b55) b36 (neg2 b78) b43
  have b40 : v 40 := u4x1 h.g40.c7344 (neg2 b62) (neg2 b75) b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b89 : v 89 := u4x3 h.g44.c7828 (neg2 b55) b41 (neg2 b76)
  have b33 : v 33 := u5x2 (d9469 v h) b41 b84 (neg2 b76) (neg2 b55)
  have b34 : v 34 := u13x7 (d10759 v h) (neg2 b62) (neg2 b55) (neg2 b89) (neg2 b40) b47 (neg2 b6) b7 b36 (neg2 b42) b49 (neg2 b5) b70
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d10980 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 42 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b6 : ¬ v 6 := u6x0 (d10979 v h) (neg2 b42) b85 b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x0 (d10978 v h) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b50 : ¬ v 50 := u5x2 h.g6.c729 (neg2 b78) b1 b6 b7
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b75 : v 75 := u5x2 h.g28.c4713 (neg2 b55) b36 (neg2 b78) b43
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b77 : ¬ v 77 := u5x2 h.g48.c8364 (neg2 b57) b7 b83 b49
  have b35 : v 35 := u5x2 h.g48.c8373 (neg2 b57) b7 b83 b49
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b64 : ¬ v 64 := u5x0 h.g30.c4959 b1 b77 b36 b43
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b62 : ¬ v 62 := u4x2 h.g19.c3532 b36 (neg2 b55) b64
  have b47 : v 47 := u5x2 h.g25.c4323 (neg2 b78) b43 b62 b49
  have b56 : ¬ v 56 := u5x2 h.g25.c4314 (neg2 b78) b43 b62 b49
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g8.c1071 b7 b56 b6
  have b33 : v 33 := u6x0 (d9471 v h) b91 b40 b90 (neg2 b75) (neg2 b55)
  have b68 : ¬ v 68 := u5x0 h.g45.c7984 b34 (neg2 b76) b84 b91
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  exact u4x4 h.g36.c6832 (neg2 b61) b32 b83 b90

theorem d10981 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 34 ∨ v 6 ∨ ¬ v 42 ∨ v 85 ∨ v 7 ∨ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u5x2 h.g29.c4779 (neg2 b57) b1 b36 b43
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b35 : v 35 := u5x2 h.g48.c8373 (neg2 b57) b7 b83 b49
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d10982 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 6 ∨ v 49 ∨ ¬ v 42 ∨ v 85 ∨ v 7 ∨ v 36 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u9x0 (d10981 v h) (neg2 b34) b6 (neg2 b42) b85 b7 b36 b43 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b71 : ¬ v 71 := u5x2 h.g27.c4590 (neg2 b50) b1 b36 b43
  have b78 : ¬ v 78 := u5x0 h.g6.c729 b1 (neg2 b50) b6 b7
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d10983 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u4x0 (d10978 v h) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10979 v h) (neg2 b42) b85 b49 b70 (neg2 b48)
  have b34 : v 34 := u6x0 (d10980 v h) (neg2 b42) b85 b49 b70 (neg2 b48)
  exact u8x8 (d10982 v h) (neg2 b34) b6 b49 (neg2 b42) b85 b7 b36 b43

theorem d10984 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 7 ∨ v 36 ∨ v 43 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  exact u4x4 h.g45.c8064 b7 b71 b42 b49

theorem d10985 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 85 ∨ v 7 ∨ v 36 ∨ v 43 ∨ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u4x1 (d9513 v h) b43 (neg2 b85) b36
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b57 : v 57 := u4x2 h.g23.c4026 b43 b47 b49
  have b63 : ¬ v 63 := u4x2 h.g23.c4029 b43 b47 b49
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  exact u5x5 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b63 b70

theorem d10986 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d10867 v h) b49 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d10961 v h) b49 b70 (neg2 b48)
  have b7 : ¬ v 7 := u4x0 (d10978 v h) b49 b70 (neg2 b48)
  have b42 : v 42 := u5x0 (d10984 v h) b7 b36 b43 b49
  have b85 : v 85 := u5x1 (d10983 v h) (neg2 b42) b49 b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x1 (d9513 v h) b43 (neg2 b85) b36
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b47 : v 47 := u7x0 (d10985 v h) (neg2 b85) b7 b36 b43 b49 b70
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b55 : v 55 := u5x2 h.g6.c720 (neg2 b78) b1 b6 b7
  have b62 : v 62 := u5x3 h.g25.c4314 (neg2 b78) b43 (neg2 b56) b49
  exact u5x5 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62) b70

theorem d10987 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 62 ∨ v 35 ∨ ¬ v 71 ∨ v 43 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : v 84 := u5x3 h.g30.c4962 (neg2 b64) b1 (neg2 b71) b43
  have b54 : v 54 := u5x2 h.g4.c530 (neg2 b71) b1 b6 (neg2 b64)
  exact u4x4 h.g17.c3315 (neg2 b84) b35 (neg2 b54) b62

theorem d10988 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 78 ∨ v 41 ∨ v 40 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : v 38 := u4x0 h.g20.c3599 b40 b41 (neg2 b69)
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b45 : ¬ v 45 := u4x1 h.g4.c435 (neg2 b38) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b32 : v 32 := u4x1 h.g35.c6456 b4 b78 b46
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32) (neg2 b39)

theorem d10989 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 26 ∨ ¬ v 19 ∨ v 50 ∨ v 64 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  have b15 : v 15 := u4x0 h.g10.c1744 b50 b20 b64
  have b22 : v 22 := u4x0 h.g12.c2392 b50 b27 b64
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b19) (neg2 b26)

theorem d10990 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b64 : ¬ v 64 := u6x0 (d10987 v h) b62 b35 (neg2 b71) b43 b6
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b75 : v 75 := u5x2 h.g44.c7816 (neg2 b55) b41 (neg2 b83) b89
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b33 : ¬ v 33 := u6x0 (d10989 v h) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)
  exact u6x6 (d9471 v h) b33 b91 b40 b90 (neg2 b75) (neg2 b55)

theorem d10991 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 35 ∨ v 76 ∨ ¬ v 71 ∨ v 29 ∨ v 41 ∨ v 42 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b68 : v 68 := u5x4 h.g4.c523 (neg2 b71) b1 b54 b61
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  exact u5x5 h.g30.c5059 (neg2 b68) b29 b77 b84 b91

theorem d10992 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 64 ∨ ¬ v 43 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  exact u4x4 h.g10.c1762 b15 b19 b20 b64

theorem d10993 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 35 ∨ v 76 ∨ ¬ v 71 ∨ v 29 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b40 : v 40 := u9x0 (d10991 v h) b35 b76 (neg2 b71) b29 b41 b42 b47 b70
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b68 : v 68 := u5x4 h.g4.c529 (neg2 b71) b1 b54 b6
  have b64 : ¬ v 64 := u5x4 h.g4.c530 (neg2 b71) b1 b54 b6
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b21 : ¬ v 21 := u6x0 (d10992 v h) b64 (neg2 b43) (neg2 b7) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b15 : v 15 := u5x1 h.g10.c1821 (neg2 b71) b54 b61 b21
  have b84 : v 84 := u5x3 h.g30.c5059 (neg2 b68) b29 b77 b91
  have b19 : ¬ v 19 := u4x2 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b40)
  exact u4x4 h.g11.c2190 (neg2 b84) b21 b19 b62

theorem d10995 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 33 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d10996 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 61 ∨ v 63 ∨ ¬ v 90 ∨ v 35 ∨ ¬ v 71 ∨ ¬ v 43 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  have b89 : ¬ v 89 := u4x0 h.g14.c2971 b26 b63 b70
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  exact u5x5 h.g12.c2469 (neg2 b71) b22 b54 b61 b28

theorem d10997 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 34 ∨ v 29 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b57 : v 57 := u11x0 (d10993 v h) b35 b76 (neg2 b71) b29 (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b40 : v 40 := u9x0 (d10991 v h) b35 b76 (neg2 b71) b29 b41 b42 b47 b70
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b90 : v 90 := u5x4 h.g29.c4780 (neg2 b57) b1 b29 b83
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b50 : ¬ v 50 := u4x2 h.g8.c1051 (neg2 b90) b6 b70
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b26 : v 26 := u10x0 (d10996 v h) b61 b63 (neg2 b90) b35 (neg2 b71) (neg2 b43) b42 b70 (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b33 : ¬ v 33 := u8x1 (d10995 v h) (neg2 b26) b50 (neg2 b40) (neg2 b34) (neg2 b36) (neg2 b7) (neg2 b5)
  have b54 : v 54 := u5x2 h.g12.c2469 (neg2 b71) b22 b61 b28
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  exact u4x4 h.g47.c8296 (neg2 b54) b35 b42 b89

theorem d10998 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 83 ∨ ¬ v 57 ∨ v 35 ∨ v 76 ∨ ¬ v 71 ∨ v 29 ∨ v 41 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b68 : v 68 := u5x4 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6
  have b64 : ¬ v 64 := u5x4 h.g4.c539 (neg2 b71) b1 (neg2 b50) b6
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b69 : v 69 := u5x4 h.g7.c859 (neg2 b83) b6 (neg2 b50) (neg2 b57)
  have b21 : ¬ v 21 := u6x0 (d10992 v h) b64 (neg2 b43) (neg2 b7) b70 (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b84 : v 84 := u4x2 h.g31.c5077 (neg2 b68) b29 b91
  have b77 : v 77 := u5x2 h.g45.c8005 (neg2 b69) b41 (neg2 b83) b91
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  exact u4x4 h.g21.c3801 (neg2 b77) b42 (neg2 b55) b61

theorem d11000 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 78 ∨ ¬ v 40 ∨ v 41 ∨ ¬ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32) (neg2 b39)

theorem d11001 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 20 ∨ v 64 ∨ v 50 ∨ ¬ v 40 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d11002 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 50 ∨ ¬ v 83 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 29 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b21 : ¬ v 21 := u6x0 (d10992 v h) b64 (neg2 b43) (neg2 b7) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b20 : v 20 := u4x1 h.g11.c2151 (neg2 b83) b55 b21
  have b77 : v 77 := u5x2 h.g45.c8005 (neg2 b69) b41 (neg2 b83) b91
  have b15 : ¬ v 15 := u4x0 h.g2.c299 (neg2 b43) (neg2 b20) (neg2 b48)
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b19 : v 19 := u4x2 h.g11.c2001 (neg2 b77) b21 b61
  have b52 : ¬ v 52 := u4x2 h.g11.c1992 (neg2 b77) b21 b61
  have b59 : ¬ v 59 := u4x2 h.g10.c1741 b15 b50 b64
  have b31 : v 31 := u4x0 h.g15.c3099 (neg2 b54) b59 b35
  have b45 : ¬ v 45 := u4x1 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b48)
  have b66 : v 66 := u4x3 h.g23.c4060 b45 b52 b59
  have b84 : v 84 := u5x3 h.g30.c5023 (neg2 b66) b15 b29 b91
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b26 : ¬ v 26 := u7x0 (d11001 v h) (neg2 b19) (neg2 b20) b64 b50 (neg2 b40) (neg2 b36)
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  have b28 : v 28 := u4x1 h.g13.c2649 (neg2 b77) b26 b61
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d11003 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : ¬ v 42 := u6x0 (d10990 v h) b85 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u7x5 (d10568 v h) (neg2 b43) b42 b85 (neg2 b49) (neg2 b36) (neg2 b48)
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b40 : v 40 := u9x0 (d10991 v h) b35 b76 (neg2 b71) b29 b41 b42 b47 b70
  have b57 : v 57 := u11x0 (d10993 v h) b35 b76 (neg2 b71) b29 (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b83 : v 83 := u11x0 (d10997 v h) b76 (neg2 b71) (neg2 b34) b29 (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b50 : ¬ v 50 := u13x0 (d10998 v h) (neg2 b83) (neg2 b57) b35 b76 (neg2 b71) b29 b41 (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b55 : v 55 := u12x0 (d11002 v h) b50 (neg2 b83) (neg2 b40) (neg2 b34) b29 (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b78 : v 78 := u9x1 (d11000 v h) (neg2 b55) (neg2 b40) b41 (neg2 b43) b42 b85 (neg2 b36) (neg2 b5)
  exact u5x5 h.g29.c4765 (neg2 b57) b1 b76 (neg2 b78) b90

theorem d11004 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 63 ∨ ¬ v 69 ∨ v 55 ∨ v 29 ∨ ¬ v 83 ∨ ¬ v 40 ∨ v 41 ∨ v 76 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 36 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b68 : v 68 := u5x4 h.g24.c4132 (neg2 b71) b43 b47 b61
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b91 : ¬ v 91 := u5x4 h.g49.c8510 (neg2 b62) b42 b35 (neg2 b84)
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  have b56 : v 56 := u5x2 h.g22.c3956 (neg2 b90) b41 (neg2 b62) (neg2 b69)
  have b77 : v 77 := u5x2 h.g45.c8005 (neg2 b69) b41 (neg2 b83) b91
  have b82 : v 82 := u4x3 h.g28.c4746 (neg2 b56) b43 (neg2 b71)
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b89 : v 89 := u5x4 h.g47.c8284 (neg2 b54) b35 (neg2 b77) (neg2 b84)
  have b33 : v 33 := u4x1 h.g41.c7512 (neg2 b68) (neg2 b82) b47
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  exact u8x8 (d10995 v h) (neg2 b26) (neg2 b33) b50 (neg2 b40) (neg2 b34) (neg2 b36) (neg2 b7) (neg2 b5)

theorem d11005 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 29 ∨ ¬ v 83 ∨ ¬ v 40 ∨ v 41 ∨ v 76 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b50 : v 50 := u19x0 (d11004 v h) b63 (neg2 b69) b55 b29 (neg2 b83) (neg2 b40) b41 b76 (neg2 b71) b35 (neg2 b34) b43 b42 (neg2 b36) b47 (neg2 b7) (neg2 b5) b70
  have b68 : v 68 := u5x4 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  exact u4x4 h.g17.c3306 (neg2 b84) b35 b55 b62

theorem d11006 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 40 ∨ v 41 ∨ v 78 ∨ v 35 ∨ v 43 ∨ v 42 ∨ v 85 ∨ v 47 ∨ v 6 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u4x0 h.g21.c3807 b42 (neg2 b55) b41
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b64 : ¬ v 64 := u5x0 h.g44.c7873 b6 b77 b41 b91
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b31 : v 31 := u4x1 h.g33.c5806 b3 b78 b85
  have b33 : v 33 := u4x1 h.g18.c3457 (neg2 b89) b63 b70
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33) (neg2 b40)

theorem d11007 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 55 ∨ ¬ v 40 ∨ v 41 ∨ v 76 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b29 : v 29 := u17x1 (d11005 v h) b55 (neg2 b83) (neg2 b40) b41 b76 (neg2 b71) b35 (neg2 b34) b43 b42 (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  exact u5x5 h.g45.c8005 (neg2 b69) b41 b77 (neg2 b83) b91

theorem d11008 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 41 ∨ ¬ v 71 ∨ v 35 ∨ v 43 ∨ v 42 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : ¬ v 57 := u5x0 h.g29.c4773 b1 (neg2 b71) b83 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4935 b43 (neg2 b71) b83
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b54 : v 54 := u5x2 h.g4.c530 (neg2 b71) b1 b6 (neg2 b64)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  exact u6x6 (d10960 v h) (neg2 b89) b41 (neg2 b29) b63 (neg2 b36) b70

theorem d11009 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 41 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b83 : v 83 := u10x0 (d11008 v h) b41 (neg2 b71) b35 b43 b42 (neg2 b36) b47 b6 b70
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b55 : ¬ v 55 := u12x0 (d11006 v h) (neg2 b40) b41 b78 b35 b43 b42 b85 b47 b6 (neg2 b5) b70
  exact u16x16 (d11007 v h) (neg2 b83) b55 (neg2 b40) b41 b76 (neg2 b71) b35 (neg2 b34) b43 b42 (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70

theorem d11010 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b40 : ¬ v 40 := u14x0 (d11009 v h) b41 (neg2 b71) b35 (neg2 b34) b43 b42 b85 (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b29 : v 29 := u9x4 (d10991 v h) b40 b35 b76 (neg2 b71) b41 b42 b47 b70
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b68 : ¬ v 68 := u4x0 h.g37.c7021 b32 b84 b91
  exact u5x5 h.g24.c4132 (neg2 b71) b43 b47 b61 b68

theorem d11011 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 29 ∨ v 76 ∨ ¬ v 71 ∨ v 35 ∨ v 43 ∨ v 42 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b68 : v 68 := u5x4 h.g24.c4132 (neg2 b71) b43 b47 b61
  have b84 : v 84 := u4x2 h.g31.c5079 (neg2 b68) b29 b43
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  exact u4x4 h.g8.c1042 (neg2 b90) b6 b56 b70

theorem d11012 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b41 : v 41 := u13x0 (d11010 v h) (neg2 b71) b35 (neg2 b34) b43 b42 b85 (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b33 : v 33 := u10x0 (d11011 v h) b29 b76 (neg2 b71) b35 b43 b42 b47 b6 b70
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b64 : ¬ v 64 := u6x0 (d10987 v h) b62 b35 (neg2 b71) b43 b6
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b68 : v 68 := u5x4 h.g4.c526 (neg2 b71) b1 b54 (neg2 b57)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  exact u4x4 h.g31.c5079 (neg2 b68) b29 b84 b43

theorem d11013 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 34 ∨ v 70 ∨ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u12x0 (d11012 v h) b35 (neg2 b34) b43 b42 b85 (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  exact u4x4 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34) (neg2 b41)

theorem d11014 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 85 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u6x0 (d11003 v h) b85 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b42 : ¬ v 42 := u6x0 (d10990 v h) b85 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  exact u11x11 (d11013 v h) b35 (neg2 b34) b70 b43 b42 b85 (neg2 b36) b47 b6 (neg2 b7) (neg2 b5)

theorem d11015 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 36 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3517 b35 b33 b34 b70
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b62 : ¬ v 62 := u5x4 (d9367 v h) b35 b33 b34 b42
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b69 : v 69 := u5x4 h.g25.c4321 (neg2 b78) b43 b47 b62
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  exact u4x4 h.g38.c7036 (neg2 b69) b39 b77 b91

theorem d11016 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 40 ∨ v 35 ∨ ¬ v 78 ∨ v 43 ∨ v 42 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g30.c4929 b43 b76 (neg2 b78)
  have b57 : ¬ v 57 := u5x0 h.g29.c4767 b1 b76 (neg2 b78) b43
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  exact u5x5 h.g6.c719 (neg2 b78) b1 b55 b6 (neg2 b64)

theorem d11017 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ v 43 ∨ v 42 ∨ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b33 : v 33 := u10x0 (d11015 v h) b35 (neg2 b78) b83 b34 b43 b42 (neg2 b36) b47 b70
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b32 : ¬ v 32 := u7x0 (d10876 v h) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)
  have b54 : ¬ v 54 := u4x1 h.g16.c3132 b32 b34 b35
  have b76 : v 76 := u9x0 (d11016 v h) b40 b35 (neg2 b78) b43 b42 b47 b6 b70
  have b68 : v 68 := u4x3 h.g5.c664 (neg2 b76) b6 b54
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b84 : v 84 := u5x3 h.g45.c7984 (neg2 b68) b34 (neg2 b76) b91
  exact u4x4 h.g17.c3312 (neg2 b84) b35 b55 b34

theorem d11018 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u6x0 (d10990 v h) b85 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11003 v h) b85 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b34 : ¬ v 34 := u6x0 (d11014 v h) b85 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b35 : v 35 := u10x0 (d11017 v h) b34 b43 b42 b85 (neg2 b36) b47 b6 (neg2 b5) b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b32 : ¬ v 32 := u7x0 (d10535 v h) (neg2 b35) (neg2 b7) b71 b85 (neg2 b36) (neg2 b29)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b63 : ¬ v 63 := u5x0 h.g40.c7372 b47 b33 b83 b90
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b64 : ¬ v 64 := u5x4 h.g6.c719 (neg2 b78) b1 b55 b6
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b40 : v 40 := u4x1 h.g41.c7542 (neg2 b69) b33 b47
  have b39 : v 39 := u4x1 h.g38.c7054 (neg2 b69) b32 b91
  have b4 : v 4 := u5x1 h.g36.c6724 (neg2 b57) b32 b83 b90
  exact u4x4 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5) (neg2 b40)

theorem d11019 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b78 : ¬ v 78 := u5x3 h.g29.c4784 (neg2 b57) b1 b29 (neg2 b85)
  have b83 : v 83 := u5x3 h.g29.c4781 (neg2 b57) b1 b29 (neg2 b85)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b55 : v 55 := u12x0 (d11002 v h) b50 (neg2 b83) (neg2 b40) (neg2 b34) b29 (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b32 : v 32 := u4x1 h.g35.c6456 b4 b78 b46
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32) (neg2 b39)

theorem d11020 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b83 : v 83 := u5x3 h.g29.c4781 (neg2 b57) b1 b29 (neg2 b85)
  have b40 : ¬ v 40 := u8x0 (d11019 v h) (neg2 b34) (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d11021 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : ¬ v 34 := u7x0 (d11020 v h) (neg2 b43) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b63 : ¬ v 63 := u8x2 (d10580 v h) (neg2 b43) b42 (neg2 b49) (neg2 b36) (neg2 b29) b70 (neg2 b48)
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b57 : ¬ v 57 := u5x0 h.g29.c4763 b1 b76 b83 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  have b21 : ¬ v 21 := u6x0 (d10992 v h) b64 (neg2 b43) (neg2 b7) b70 (neg2 b48)
  have b13 : ¬ v 13 := u4x2 h.g1.c215 (neg2 b8) (neg2 b43) (neg2 b48)
  have b14 : ¬ v 14 := u4x2 h.g1.c216 (neg2 b8) (neg2 b43) (neg2 b49)
  have b52 : ¬ v 52 := u5x0 h.g47.c8242 b21 b35 b42 b89
  have b10 : v 10 := u4x0 h.g8.c1125 b52 b13 b14
  have b31 : v 31 := u4x0 h.g15.c3096 b52 b34 b35
  exact u4x4 h.g1.c170 (neg2 b8) (neg2 b29) (neg2 b10) (neg2 b31)

theorem d11022 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 41 ∨ ¬ v 40 ∨ v 29 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b54 : ¬ v 54 := u5x2 h.g17.c3340 (neg2 b85) b29 b63 b70
  have b33 : v 33 := u5x2 h.g18.c3351 (neg2 b85) b29 b63 b35
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b26 : ¬ v 26 := u8x0 (d10995 v h) (neg2 b33) b50 (neg2 b40) (neg2 b34) (neg2 b36) (neg2 b7) (neg2 b5)
  have b90 : ¬ v 90 := u4x3 h.g45.c8009 (neg2 b69) b41 b77
  have b91 : v 91 := u5x4 h.g45.c8005 (neg2 b69) b41 b77 (neg2 b83)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b15 : ¬ v 15 := u4x0 h.g2.c237 (neg2 b22) (neg2 b21) (neg2 b28)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  exact u5x5 h.g11.c2215 (neg2 b85) b15 b19 b63 b70

theorem d11023 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 40 ∨ v 29 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b55 : v 55 := u15x0 (d11022 v h) b41 (neg2 b40) b29 b35 (neg2 b34) b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b76 : ¬ v 76 := u4x0 h.g21.c3780 b41 (neg2 b55) b42
  have b63 : ¬ v 63 := u5x0 h.g40.c7358 b47 b76 (neg2 b82) (neg2 b89)
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b33 : v 33 := u5x2 h.g18.c3351 (neg2 b85) b29 b63 b35
  exact u8x8 (d10995 v h) (neg2 b26) (neg2 b33) b50 (neg2 b40) (neg2 b34) (neg2 b36) (neg2 b7) (neg2 b5)

theorem d11024 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 82 ∨ v 29 ∨ ¬ v 85 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  exact u4x4 h.g40.c7377 (neg2 b63) b47 b33 (neg2 b82)

theorem d11025 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 29 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b33 : v 33 := u6x0 (d11024 v h) (neg2 b82) b29 (neg2 b85) b47 b70
  have b41 : v 41 := u14x0 (d11023 v h) (neg2 b40) b29 b35 (neg2 b34) b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d11026 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b40 : ¬ v 40 := u13x0 (d11025 v h) b29 b35 (neg2 b34) b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b63 : ¬ v 63 := u5x3 h.g26.c4423 (neg2 b82) b47 (neg2 b56) b69
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  exact u5x5 h.g22.c3936 (neg2 b89) b40 (neg2 b55) b63 b42

theorem d11027 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 55 ∨ v 33 ∨ v 41 ∨ v 35 ∨ v 43 ∨ v 42 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b77 : v 77 := u4x2 h.g45.c8008 (neg2 b69) b41 b91
  exact u4x4 h.g21.c3798 (neg2 b77) b42 b54 b41

theorem d11028 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 33 ∨ v 41 ∨ v 35 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b83 : ¬ v 83 := u10x0 (d11027 v h) b55 b33 b41 b35 b43 b42 b47 b6 b70
  have b71 : ¬ v 71 := u10x2 (d11008 v h) b83 b41 b35 b43 b42 (neg2 b36) b47 b6 b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g29.c4763 b1 b76 b83 (neg2 b85)
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d11029 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 41 ∨ ¬ v 29 ∨ v 35 ∨ v 43 ∨ v 42 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u4x0 h.g21.c3807 b42 (neg2 b55) b41
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b64 : ¬ v 64 := u5x0 h.g44.c7873 b6 b77 b41 b91
  have b63 : v 63 := u6x3 (d10960 v h) (neg2 b89) b41 (neg2 b29) (neg2 b36) b70
  exact u4x4 h.g23.c4027 b43 b47 (neg2 b63) b64

theorem d11030 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u6x0 (d11021 v h) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u12x0 (d11026 v h) b35 (neg2 b34) b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b55 : ¬ v 55 := u10x0 (d11029 v h) b41 (neg2 b29) b35 b43 b42 (neg2 b36) b47 b6 b70
  have b33 : v 33 := u11x1 (d11028 v h) b55 b41 b35 b43 b42 (neg2 b85) (neg2 b36) b47 b6 b70
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  exact u4x4 h.g26.c4429 (neg2 b82) b47 b62 b69

theorem d11031 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 56 ∨ ¬ v 85 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3517 b35 b33 b34 b70
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  exact u4x4 h.g24.c4240 (neg2 b75) b47 b61 b68

end Cached8101.SevenCore
