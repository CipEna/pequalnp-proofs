import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup07

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11033 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 84 ∨ v 83 ∨ v 40 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b57 : ¬ v 57 := u5x0 h.g29.c4763 b1 b76 b83 (neg2 b85)
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  exact u5x5 h.g44.c7885 (neg2 b64) b6 b34 b84 b91

theorem d11034 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 76 ∨ v 84 ∨ v 40 ∨ v 35 ∨ v 42 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b77 : v 77 := u5x2 h.g30.c4952 (neg2 b64) b1 b84 (neg2 b85)
  have b90 : ¬ v 90 := u5x4 h.g44.c7877 (neg2 b64) b6 (neg2 b76) b84
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  exact u5x5 h.g48.c8476 (neg2 b61) b35 (neg2 b77) b42 b90

theorem d11035 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 40 ∨ v 35 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b76 : v 76 := u11x0 (d11033 v h) b84 b83 b40 b34 b43 b42 (neg2 b85) b47 b6 b70
  have b64 : ¬ v 64 := u8x0 (d11034 v h) (neg2 b76) b84 b40 b35 b42 (neg2 b85) b6
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d11036 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 29 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b33 : v 33 := u9x0 (d11031 v h) b35 b34 b43 b42 (neg2 b56) (neg2 b85) b47 b70
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b55 : v 55 := u10x0 (d11035 v h) b40 b35 b34 b43 b42 (neg2 b85) b47 b6 b70
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b64 : v 64 := u4x3 h.g23.c4018 b43 (neg2 b56) (neg2 b63)
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b54 : v 54 := u4x2 h.g5.c665 (neg2 b76) b6 (neg2 b64)
  have b84 : v 84 := u5x3 h.g44.c7885 (neg2 b64) b6 b34 b91
  exact u4x4 h.g17.c3321 (neg2 b84) b35 (neg2 b54) b34

theorem d11037 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ v 63 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  exact u5x5 h.g14.c2863 (neg2 b85) b22 b26 b63 b70

theorem d11038 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 28 ∨ v 54 ∨ v 68 ∨ ¬ v 69 ∨ ¬ v 83 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b91 : v 91 := u5x4 h.g45.c8023 (neg2 b69) b41 b34 (neg2 b83)
  have b74 : v 74 := u4x1 h.g46.c8144 b28 b42 (neg2 b91)
  have b39 : v 39 := u5x1 h.g20.c3715 (neg2 b74) b54 b41 b68
  have b4 : v 4 := u5x1 h.g5.c610 (neg2 b74) b54 b6 b68
  exact u4x4 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5) (neg2 b40)

theorem d11039 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 55 ∨ ¬ v 40 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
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
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : v 35 := u10x0 (d11036 v h) (neg2 b29) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b69 : v 69 := u4x3 h.g17.c3301 (neg2 b83) b34 b33
  have b68 : ¬ v 68 := u4x3 h.g17.c3302 (neg2 b83) b34 b33
  have b54 : ¬ v 54 := u4x0 h.g43.c7807 b34 (neg2 b83) b89
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b28 : ¬ v 28 := u8x0 (d11037 v h) b63 (neg2 b35) (neg2 b29) (neg2 b85) (neg2 b7) (neg2 b5) b70
  have b27 : v 27 := u4x1 h.g14.c2799 (neg2 b83) b55 b28
  have b41 : v 41 := u11x0 (d11038 v h) b28 b54 b68 (neg2 b69) (neg2 b83) (neg2 b40) b34 b42 b6 (neg2 b5)
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b26 : ¬ v 26 := u4x0 h.g3.c355 (neg2 b40) (neg2 b27) (neg2 b41)
  exact u5x5 h.g14.c2863 (neg2 b85) b22 b26 b63 b70

theorem d11040 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 41 ∨ v 64 ∨ ¬ v 40 ∨ v 50 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d11041 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 28 ∨ v 63 ∨ v 83 ∨ ¬ v 40 ∨ ¬ v 29 ∨ v 34 ∨ v 43 ∨ v 42 ∨ v 50 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b76 : v 76 := u5x2 h.g29.c4763 (neg2 b57) b1 b83 (neg2 b85)
  have b41 : v 41 := u7x0 (d10552 v h) b34 (neg2 b76) b42 (neg2 b36) (neg2 b29) b70
  have b26 : ¬ v 26 := u6x0 (d11040 v h) (neg2 b41) b64 (neg2 b40) b50 (neg2 b36)
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  have b27 : v 27 := u4x1 h.g13.c2628 (neg2 b76) b26 b28
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d11042 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 64 ∨ v 28 ∨ v 55 ∨ v 90 ∨ v 89 ∨ ¬ v 29 ∨ v 34 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b84 : v 84 := u5x3 h.g30.c4952 (neg2 b64) b1 b77 (neg2 b85)
  exact u4x4 h.g14.c2820 (neg2 b84) b28 b55 b62

theorem d11043 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 64 ∨ v 28 ∨ v 34 ∨ v 42 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b91 : v 91 := u5x4 h.g44.c7885 (neg2 b64) b6 b34 b84
  have b77 : v 77 := u5x2 h.g30.c4952 (neg2 b64) b1 b84 (neg2 b85)
  exact u4x4 h.g46.c8153 b28 (neg2 b77) b42 (neg2 b91)

theorem d11044 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 40 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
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
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : v 35 := u10x0 (d11036 v h) (neg2 b29) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b83 : ¬ v 83 := u13x0 (d11039 v h) b55 (neg2 b40) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b28 : ¬ v 28 := u8x0 (d11037 v h) b63 (neg2 b35) (neg2 b29) (neg2 b85) (neg2 b7) (neg2 b5) b70
  have b64 : v 64 := u14x0 (d11041 v h) b28 b63 b83 (neg2 b40) (neg2 b29) b34 b43 b42 b50 (neg2 b85) (neg2 b36) b47 b70
  have b41 : v 41 := u12x0 (d11042 v h) (neg2 b64) b28 b55 b90 b89 (neg2 b29) b34 b42 (neg2 b85) (neg2 b36) b70
  have b84 : v 84 := u7x0 (d11043 v h) (neg2 b64) b28 b34 b42 (neg2 b85) b6
  have b27 : v 27 := u4x3 h.g14.c2826 (neg2 b84) b28 b55
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b26 : ¬ v 26 := u4x0 h.g3.c355 (neg2 b40) (neg2 b27) (neg2 b41)
  exact u5x5 h.g14.c2863 (neg2 b85) b22 b26 b63 b70

theorem d11045 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 41 ∨ ¬ v 75 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 43 ∨ v 50 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b26 : ¬ v 26 := u6x0 (d11040 v h) (neg2 b41) b64 (neg2 b40) b50 (neg2 b36)
  have b28 : ¬ v 28 := u8x0 (d11037 v h) b63 (neg2 b35) (neg2 b29) (neg2 b85) (neg2 b7) (neg2 b5) b70
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  have b27 : v 27 := u4x2 h.g13.c2601 (neg2 b75) b26 b28
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d11046 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 75 ∨ v 33 ∨ v 34 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  exact u4x4 h.g17.c3302 (neg2 b83) b34 b33 (neg2 b68)

theorem d11047 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 34 ∨ v 43 ∨ v 42 ∨ ¬ v 85 ∨ ¬ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : v 35 := u10x0 (d11036 v h) (neg2 b29) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b55 : v 55 := u12x0 (d11044 v h) (neg2 b40) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b64 : v 64 := u14x0 (d11045 v h) (neg2 b41) (neg2 b75) (neg2 b40) (neg2 b35) (neg2 b29) b43 b50 (neg2 b85) (neg2 b36) b47 (neg2 b7) (neg2 b5) b70
  have b63 : ¬ v 63 := u5x0 (d11046 v h) (neg2 b75) b33 b34 b47
  have b28 : ¬ v 28 := u8x0 (d11037 v h) b63 (neg2 b35) (neg2 b29) (neg2 b85) (neg2 b7) (neg2 b5) b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3988 b42 (neg2 b55) b63 b70
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b26 : v 26 := u4x1 h.g13.c2595 (neg2 b75) b61 b28
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d11048 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u6x0 (d11021 v h) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b34 : ¬ v 34 := u6x0 (d11030 v h) b42 (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b35 : v 35 := u10x0 (d11036 v h) (neg2 b29) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b40 : ¬ v 40 := u11x0 (d11047 v h) b34 b43 b42 (neg2 b85) (neg2 b36) b47 b6 (neg2 b7) (neg2 b5) b70
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  exact u4x4 h.g26.c4429 (neg2 b82) b47 b62 b69

theorem d11049 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 ∨ v 89 ∨ v 43 ∨ v 41 ∨ v 40 ∨ ¬ v 42 ∨ ¬ v 56 ∨ v 50 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b76 : ¬ v 76 := u5x2 h.g44.c7825 (neg2 b55) b41 (neg2 b83) b89
  exact u4x4 h.g40.c7335 (neg2 b62) b40 b76 b47

theorem d11050 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ v 43 ∨ v 41 ∨ v 40 ∨ ¬ v 56 ∨ ¬ v 85 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  exact u5x5 h.g28.c4736 (neg2 b56) b43 b75 b82 (neg2 b85)

theorem d11051 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 43 ∨ v 41 ∨ v 40 ∨ ¬ v 42 ∨ ¬ v 56 ∨ ¬ v 85 ∨ ¬ v 7 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : ¬ v 75 := u4x0 h.g21.c3761 b40 b41 (neg2 b69)
  have b78 : v 78 := u7x1 (d10988 v h) (neg2 b69) b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  exact u5x5 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b78) (neg2 b85)

theorem d11052 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 69 ∨ v 43 ∨ v 40 ∨ ¬ v 56 ∨ ¬ v 85 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b82 : ¬ v 82 := u5x0 h.g26.c4423 b47 (neg2 b56) (neg2 b63) b69
  exact u5x5 h.g28.c4736 (neg2 b56) b43 b75 b82 (neg2 b85)

theorem d11053 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 56 ∨ ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u4x4 h.g36.c6705 (neg2 b56) b46 b32 b39

theorem d11054 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 4 ∨ ¬ v 33 ∨ ¬ v 29 ∨ ¬ v 34 ∨ v 69 ∨ v 89 ∨ v 90 ∨ v 43 ∨ v 40 ∨ ¬ v 42 ∨ ¬ v 85 ∨ v 47 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u5x0 h.g6.c718 b1 b55 b6 b69
  have b83 : ¬ v 83 := u4x0 h.g7.c853 b6 b55 b69
  have b81 : ¬ v 81 := u5x0 h.g6.c799 b4 b55 b6 b69
  have b74 : v 74 := u7x0 (d9501 v h) b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g36.c6715 b4 (neg2 b74) b83 b90
  have b46 : v 46 := u4x3 h.g34.c6447 b4 (neg2 b74) b78
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b54 : v 54 := u5x2 h.g5.c611 (neg2 b74) b4 b6 (neg2 b64)
  exact u4x4 h.g36.c6649 (neg2 b54) b32 b39 b89

theorem d11055 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b42 : v 42 := u5x0 (d11048 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b69 : ¬ v 69 := u9x0 (d11051 v h) b43 b41 b40 (neg2 b42) (neg2 b56) (neg2 b85) (neg2 b7) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u13x0 (d11049 v h) b35 b89 b43 b41 b40 (neg2 b42) (neg2 b56) b50 b47 b6 (neg2 b7) (neg2 b49)
  have b33 : v 33 := u8x0 (d11050 v h) b35 b43 b41 b40 (neg2 b56) (neg2 b85) b47
  have b4 : ¬ v 4 := u7x0 (d11053 v h) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b5)
  have b55 : v 55 := u16x0 (d11054 v h) b4 (neg2 b33) (neg2 b29) (neg2 b34) b69 b89 b90 b43 b40 (neg2 b42) (neg2 b85) b47 b6 (neg2 b49) (neg2 b48)
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11056 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11018 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b42 : v 42 := u5x0 (d11048 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b69 : ¬ v 69 := u9x0 (d11051 v h) b43 b41 b40 (neg2 b42) (neg2 b56) (neg2 b85) (neg2 b7) (neg2 b49)
  have b34 : ¬ v 34 := u5x0 (d11055 v h) (neg2 b36) (neg2 b7) b70 (neg2 b48)
  have b29 : v 29 := u7x0 (d10792 v h) (neg2 b7) b50 b34 (neg2 b85) (neg2 b5) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b33 : v 33 := u8x0 (d11050 v h) b35 b43 b41 b40 (neg2 b56) (neg2 b85) b47
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b4 : ¬ v 4 := u7x0 (d11053 v h) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b5)
  have b81 : ¬ v 81 := u5x0 h.g6.c799 b4 b55 b6 b69
  have b74 : v 74 := u7x0 (d9501 v h) b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g36.c6715 b4 (neg2 b74) b83 b90
  have b64 : ¬ v 64 := u5x4 h.g5.c605 (neg2 b74) b4 b54 b61
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d11057 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ v 85 ∨ v 42 ∨ v 36 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b68 : v 68 := u5x4 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b54 : v 54 := u5x2 h.g20.c3636 (neg2 b71) b36 b41 b42
  have b57 : ¬ v 57 := u5x0 h.g29.c4768 b1 b76 b36 b90
  exact u4x4 h.g15.c3044 b29 (neg2 b54) b57 (neg2 b68)

theorem d11058 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b62 : ¬ v 62 := u7x3 (d9885 v h) b36 b29 b47 (neg2 b7) b6 b70
  have b41 : v 41 := u7x0 (d11057 v h) b29 b85 b42 b36 b6 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b78 : ¬ v 78 := u5x0 h.g16.c3162 b29 b33 b62 b35
  have b71 : v 71 := u4x1 h.g42.c7570 b6 b78 b85
  have b54 : v 54 := u5x2 h.g20.c3630 (neg2 b71) b36 b61 b42
  have b55 : ¬ v 55 := u5x2 h.g20.c3639 (neg2 b71) b36 b61 b42
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b83 : v 83 := u5x3 h.g40.c7373 (neg2 b63) b47 b33 (neg2 b89)
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d11059 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 ∨ ¬ v 78 ∨ v 34 ∨ v 42 ∨ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b62 : ¬ v 62 := u7x3 (d9885 v h) b36 b29 b47 (neg2 b7) b6 b70
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b55 : v 55 := u5x2 h.g16.c3144 (neg2 b78) b29 b62 b35
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  exact u5x5 h.g29.c4786 (neg2 b57) b1 b29 b36 b90

theorem d11060 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 77 ∨ v 35 ∨ v 83 ∨ v 34 ∨ v 42 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  exact u4x4 h.g21.c3792 (neg2 b77) b42 b54 b61

theorem d11061 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 33 ∨ ¬ v 77 ∨ v 68 ∨ v 21 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u4x2 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b48)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  exact u5x5 h.g11.c2005 (neg2 b77) b21 b19 b20 b68

theorem d11062 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 35 ∨ v 83 ∨ v 42 ∨ v 36 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b90 : v 90 := u5x4 h.g48.c8506 (neg2 b62) b42 b35 b83
  exact u4x4 h.g8.c1051 (neg2 b90) b6 (neg2 b50) b70

theorem d11063 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 34 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b29 : v 29 := u10x0 (d11059 v h) b35 (neg2 b78) b34 b42 b36 b47 b6 (neg2 b7) b70
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b64 : ¬ v 64 := u5x4 h.g6.c719 (neg2 b78) b1 b55 b6
  have b21 : ¬ v 21 := u6x0 (d10992 v h) b64 (neg2 b43) (neg2 b7) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b15 : v 15 := u5x1 h.g11.c2010 (neg2 b78) b55 b62 b21
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b33 : ¬ v 33 := u8x1 (d11061 v h) (neg2 b15) (neg2 b77) b68 b21 (neg2 b29) (neg2 b43) (neg2 b48)
  exact u8x8 (d11060 v h) b33 (neg2 b77) b35 b83 b34 b42 b47 b70

theorem d11064 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 54 ∨ ¬ v 77 ∨ ¬ v 33 ∨ ¬ v 55 ∨ v 35 ∨ v 83 ∨ ¬ v 40 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b61 : v 61 := u4x3 h.g21.c3801 (neg2 b77) b42 (neg2 b55)
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b59 : ¬ v 59 := u4x3 h.g11.c1986 (neg2 b77) b21 b54
  have b31 : v 31 := u4x1 h.g34.c6185 (neg2 b61) b83 (neg2 b87)
  have b38 : v 38 := u4x0 h.g19.c3585 (neg2 b55) b59 b42
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33) (neg2 b40)

theorem d11065 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 89 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  exact u4x4 h.g12.c2329 (neg2 b89) b19 b20 b70

theorem d11066 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 21 ∨ ¬ v 55 ∨ v 35 ∨ v 83 ∨ v 34 ∨ ¬ v 40 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b90 : v 90 := u5x2 (d9045 v h) b42 b35 (neg2 b77) (neg2 b55)
  have b54 : v 54 := u9x1 (d11064 v h) b21 (neg2 b77) (neg2 b33) (neg2 b55) b35 b83 (neg2 b40) b42
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d11067 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 56 ∨ v 82 ∨ ¬ v 87 ∨ ¬ v 55 ∨ ¬ v 41 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b38 : v 38 := u4x1 h.g33.c6011 (neg2 b55) b75 (neg2 b87)
  exact u4x4 h.g4.c434 (neg2 b38) (neg2 b45) (neg2 b41) (neg2 b48)

theorem d11068 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 50 ∨ v 64 ∨ ¬ v 33 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d11069 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 69 ∨ ¬ v 89 ∨ v 62 ∨ ¬ v 78 ∨ ¬ v 43 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b22 : v 22 := u5x1 h.g13.c2674 (neg2 b78) b26 b62 b69
  have b27 : v 27 := u4x2 h.g14.c2977 (neg2 b89) b26 b70
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d11070 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 83 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b29 : v 29 := u10x0 (d11059 v h) b35 (neg2 b78) b34 b42 b36 b47 b6 (neg2 b7) b70
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b55 : v 55 := u10x0 (d11063 v h) b35 (neg2 b78) b83 b34 (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b21 : ¬ v 21 := u5x0 (d11065 v h) (neg2 b89) (neg2 b7) b70 (neg2 b48)
  have b77 : ¬ v 77 := u9x0 (d11066 v h) b21 (neg2 b55) b35 b83 b34 (neg2 b40) b42 b70
  have b69 : ¬ v 69 := u5x0 h.g31.c5089 b36 b77 (neg2 b78) b91
  have b64 : ¬ v 64 := u5x0 h.g30.c4957 b1 b77 b36 b91
  have b26 : v 26 := u8x0 (d11069 v h) b69 (neg2 b89) b62 (neg2 b78) (neg2 b43) b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g6.c727 (neg2 b78) b1 b6 b69
  exact u7x7 (d11068 v h) (neg2 b26) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)

theorem d11071 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 43 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b34 : ¬ v 34 := u8x0 (d11058 v h) (neg2 b40) (neg2 b43) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b35 : v 35 := u11x0 (d11070 v h) (neg2 b78) b83 (neg2 b41) b34 (neg2 b40) (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b55 : v 55 := u5x2 h.g6.c719 (neg2 b78) b1 b6 (neg2 b64)
  exact u4x4 h.g28.c4732 (neg2 b55) b36 b29 b89

theorem d11072 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 43 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b40 : ¬ v 40 := u7x0 (d11071 v h) (neg2 b43) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b50 : ¬ v 50 := u4x2 h.g8.c1051 (neg2 b90) b6 b70
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b71 : ¬ v 71 := u5x0 h.g20.c3648 b36 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b55 : v 55 := u5x2 h.g16.c3144 (neg2 b78) b29 b62 b35
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b87 : ¬ v 87 := u7x3 (d11067 v h) b75 (neg2 b56) b82 (neg2 b55) (neg2 b41) (neg2 b48)
  have b21 : ¬ v 21 := u5x0 (d11065 v h) (neg2 b89) (neg2 b7) b70 (neg2 b48)
  exact u4x4 h.g46.c8134 b21 b35 b42 b87

theorem d11073 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 54 ∨ ¬ v 20 ∨ ¬ v 77 ∨ ¬ v 19 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d11074 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 34 ∨ v 40 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b29 : v 29 := u10x0 (d11059 v h) b35 (neg2 b78) b34 b42 b36 b47 b6 (neg2 b7) b70
  have b55 : v 55 := u10x0 (d11063 v h) b35 (neg2 b78) b83 b34 (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b21 : ¬ v 21 := u5x0 (d11065 v h) (neg2 b89) (neg2 b7) b70 (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b38 : v 38 := u4x1 h.g33.c6011 (neg2 b55) b75 (neg2 b87)
  have b45 : ¬ v 45 := u4x1 h.g4.c434 (neg2 b38) (neg2 b41) (neg2 b48)
  have b73 : ¬ v 73 := u4x2 h.g34.c6231 (neg2 b63) b45 b83
  have b31 : v 31 := u5x2 h.g34.c6239 (neg2 b63) b45 b83 (neg2 b87)
  have b66 : v 66 := u4x3 h.g23.c4081 b45 b47 (neg2 b63)
  have b19 : v 19 := u4x0 h.g39.c7146 b73 b40 b47
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  have b50 : ¬ v 50 := u5x2 h.g7.c970 (neg2 b87) b3 b6 b70
  have b56 : v 56 := u5x2 h.g7.c961 (neg2 b87) b3 b6 b70
  have b77 : v 77 := u5x2 h.g30.c5008 (neg2 b66) b15 (neg2 b78) b91
  have b20 : v 20 := u4x2 h.g10.c1746 b15 b50 b21
  have b82 : v 82 := u7x2 (d11067 v h) b75 (neg2 b56) (neg2 b87) (neg2 b55) (neg2 b41) (neg2 b48)
  have b90 : v 90 := u5x2 (d9045 v h) b42 b35 (neg2 b77) (neg2 b55)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b26 : ¬ v 26 := u7x0 (d11073 v h) b54 (neg2 b20) (neg2 b77) (neg2 b19) (neg2 b7) (neg2 b5)
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b27 : v 27 := u4x2 h.g14.c2977 (neg2 b89) b26 b70
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d11075 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b40 : ¬ v 40 := u7x0 (d11071 v h) (neg2 b43) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b34 : ¬ v 34 := u7x0 (d11072 v h) (neg2 b43) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b35 : v 35 := u10x0 (d11074 v h) (neg2 b78) b83 b34 b40 (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 (d10720 v h) b40 (neg2 b78) b33 b29 b47

theorem d11076 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 77 ∨ v 35 ∨ v 83 ∨ v 42 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b54 : v 54 := u4x2 h.g21.c3792 (neg2 b77) b42 b61
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  exact u4x4 h.g47.c8296 (neg2 b54) b35 b42 b89

theorem d11077 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11075 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b69 : v 69 := u5x4 h.g25.c4321 (neg2 b78) b43 b47 b62
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b33 : v 33 := u7x0 (d11076 v h) (neg2 b77) b35 b83 b42 b47 b70
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b56 : ¬ v 56 := u4x0 h.g28.c4743 b43 b75 b36
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  exact u4x4 h.g8.c1042 (neg2 b90) b6 b56 b70

theorem d11078 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 40 ∨ ¬ v 33 ∨ v 91 ∨ v 35 ∨ v 34 ∨ ¬ v 41 ∨ ¬ v 78 ∨ v 43 ∨ v 42 ∨ v 36 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u4x0 (d10962 v h) b34 b36 b43
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b64 : ¬ v 64 := u5x4 h.g6.c719 (neg2 b78) b1 b55 b6
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b26 : ¬ v 26 := u7x0 (d11068 v h) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)
  exact u4x4 h.g14.c2971 (neg2 b89) b26 b63 b70

theorem d11079 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 35 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11075 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b69 : v 69 := u5x4 h.g25.c4321 (neg2 b78) b43 b47 b62
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b33 : v 33 := u7x0 (d11076 v h) (neg2 b77) b35 b83 b42 b47 b70
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b34 : ¬ v 34 := u6x0 (d11077 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b55 : v 55 := u14x0 (d11078 v h) (neg2 b40) (neg2 b33) b91 b35 b34 (neg2 b41) (neg2 b78) b43 b42 b36 b47 b6 b70
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b21 : v 21 := u9x1 (d11066 v h) (neg2 b77) (neg2 b55) b35 b83 b34 (neg2 b40) b42 b70
  exact u5x5 (d11065 v h) (neg2 b21) (neg2 b89) (neg2 b7) b70 (neg2 b48)

theorem d11080 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u6x0 (d11077 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11075 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b69 : v 69 := u5x4 h.g25.c4321 (neg2 b78) b43 b47 b62
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b40 : ¬ v 40 := u7x0 (d11079 v h) b35 b85 b42 (neg2 b7) b70 (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b56 : ¬ v 56 := u4x0 h.g28.c4743 b43 b75 b36
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  exact u4x4 h.g18.c3472 (neg2 b90) b34 b56 b70

theorem d11081 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 40 ∨ ¬ v 35 ∨ v 34 ∨ v 43 ∨ v 85 ∨ v 42 ∨ v 36 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b29 : v 29 := u4x0 (d10962 v h) b34 b36 b43
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b64 : ¬ v 64 := u5x4 h.g6.c719 (neg2 b78) b1 b55 b6
  have b77 : v 77 := u4x2 h.g31.c5094 (neg2 b69) b36 b43
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b62 : ¬ v 62 := u4x0 h.g48.c8503 b42 (neg2 b77) b90
  have b54 : v 54 := u4x2 h.g21.c3792 (neg2 b77) b42 b61
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b31 : v 31 := u11x6 (d9437 v h) b34 b33 (neg2 b77) b70 b55 (neg2 b35) (neg2 b78) (neg2 b29) b62 b42
  have b82 : v 82 := u5x3 h.g43.c7795 (neg2 b54) b34 (neg2 b76) b89
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b68 : ¬ v 68 := u5x4 h.g16.c3257 (neg2 b82) b33 b55 b34
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b19 : v 19 := u4x0 h.g39.c7161 b33 (neg2 b82) b47
  have b38 : v 38 := u4x2 h.g33.c5794 b3 b71 b85
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b24 : ¬ v 24 := u4x0 h.g3.c349 (neg2 b38) (neg2 b26) (neg2 b40)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b52 : ¬ v 52 := u5x0 h.g47.c8224 b21 b75 b42 b89
  exact u4x4 h.g12.c2448 b24 b52 b27 b28

theorem d11082 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 89 ∨ ¬ v 78 ∨ v 43 ∨ v 42 ∨ v 36 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u4x2 h.g19.c3534 b36 (neg2 b55) b42
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b69 : v 69 := u5x4 h.g25.c4321 (neg2 b78) b43 b47 b62
  exact u4x4 h.g31.c5094 (neg2 b69) b36 b77 b43

theorem d11083 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u6x0 (d11075 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b34 : ¬ v 34 := u6x0 (d11077 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b35 : v 35 := u6x0 (d11080 v h) b85 b42 (neg2 b7) b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b55 : ¬ v 55 := u7x0 (d11082 v h) b89 (neg2 b78) b43 b42 b36 b47
  have b69 : v 69 := u5x4 h.g6.c718 (neg2 b78) b1 b55 b6
  have b40 : ¬ v 40 := u13x1 (d11081 v h) b55 (neg2 b35) b34 b43 b85 b42 b36 b47 b6 (neg2 b7) (neg2 b5) b70
  exact u4x4 h.g41.c7542 (neg2 b69) b40 b33 b47

theorem d11084 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 75 ∨ v 35 ∨ ¬ v 76 ∨ v 62 ∨ v 42 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b63 : ¬ v 63 := u4x2 h.g24.c4243 (neg2 b75) b47 b68
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  exact u4x4 h.g47.c8296 (neg2 b54) b35 b42 b89

theorem d11085 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d11083 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b33 : v 33 := u9x0 (d11084 v h) (neg2 b75) b35 (neg2 b76) b62 b42 b47 b6 b70
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  exact u4x4 h.g40.c7371 (neg2 b63) b47 (neg2 b75) b40

theorem d11086 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ ¬ v 76 ∨ v 62 ∨ ¬ v 56 ∨ ¬ v 29 ∨ v 42 ∨ v 47 ∨ v 6 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b75 : ¬ v 75 := u9x1 (d11084 v h) b33 b35 (neg2 b76) b62 b42 b47 b6 b70
  have b46 : v 46 := u4x1 h.g36.c6681 (neg2 b56) b75 b82
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32) (neg2 b46)

theorem d11087 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 78 ∨ ¬ v 40 ∨ ¬ v 33 ∨ ¬ v 56 ∨ v 71 ∨ ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b3 : v 3 := u4x0 h.g32.c5789 b71 b78 (neg2 b87)
  have b38 : ¬ v 38 := u4x1 h.g0.c97 (neg2 b3) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u4x1 h.g0.c76 (neg2 b3) (neg2 b5) (neg2 b33)
  exact u5x5 h.g33.c6056 (neg2 b56) b45 b31 b38 (neg2 b87)

theorem d11088 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 85 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  exact u5x5 h.g11.c2221 (neg2 b85) b15 b19 b20 b70

theorem d11089 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 91 ∨ v 35 ∨ v 34 ∨ ¬ v 85 ∨ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  exact u7x7 (d9403 v h) (neg2 b55) b54 b68 b1 b42 b36 (neg2 b85)

theorem d11090 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 43 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d11083 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11085 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b21 : ¬ v 21 := u6x0 (d11088 v h) (neg2 b43) (neg2 b85) (neg2 b7) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b83 : ¬ v 83 := u7x0 (d11089 v h) b91 b35 b34 (neg2 b85) b42 b36
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b33 : v 33 := u12x0 (d11086 v h) b35 (neg2 b43) b34 (neg2 b76) b62 (neg2 b56) (neg2 b29) b42 b47 b6 b70
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b78 : v 78 := u9x1 (d11087 v h) (neg2 b87) (neg2 b40) (neg2 b33) (neg2 b56) b71 (neg2 b7) (neg2 b49) (neg2 b5)
  exact u11x11 (d11070 v h) b35 (neg2 b78) b83 (neg2 b41) b34 (neg2 b40) (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)

theorem d11091 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u5x0 (d11085 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b85 : v 85 := u5x0 (d11083 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b33 : v 33 := u12x0 (d11086 v h) b35 (neg2 b43) b34 (neg2 b76) b62 (neg2 b56) (neg2 b29) b42 b47 b6 b70
  have b21 : ¬ v 21 := u6x0 (d11088 v h) (neg2 b43) (neg2 b85) (neg2 b7) b70 (neg2 b48)
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b83 : ¬ v 83 := u7x0 (d11089 v h) b91 b35 b34 (neg2 b85) b42 b36
  have b40 : ¬ v 40 := u6x0 (d11090 v h) (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b78 : ¬ v 78 := u10x1 (d11074 v h) b35 b83 b34 b40 (neg2 b43) b42 (neg2 b7) b70 (neg2 b48)
  have b3 : v 3 := u4x0 h.g32.c5789 b71 b78 (neg2 b87)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u4x1 h.g0.c76 (neg2 b3) (neg2 b5) (neg2 b33)
  exact u5x5 h.g34.c6239 (neg2 b63) b45 b31 b83 (neg2 b87)

theorem d11092 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 40 ∨ v 35 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11083 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11091 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11085 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b33 : v 33 := u9x0 (d11031 v h) b35 b34 b43 b42 (neg2 b56) (neg2 b85) b47 b70
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b87 : ¬ v 87 := u9x0 (d11087 v h) b78 (neg2 b40) (neg2 b33) (neg2 b56) b71 (neg2 b7) (neg2 b49) (neg2 b5)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b89 : ¬ v 89 := u5x1 (d11065 v h) (neg2 b21) (neg2 b7) b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x2 h.g42.c7645 b20 b34 b87
  have b80 : v 80 := u4x2 h.g42.c7642 b20 b34 b87
  have b82 : ¬ v 82 := u4x2 h.g39.c7152 b19 (neg2 b75) b47
  have b59 : ¬ v 59 := u5x0 h.g39.c7257 b19 (neg2 b75) b83 b47
  have b66 : ¬ v 66 := u4x3 h.g10.c1946 (neg2 b75) b19 b61
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b31 : v 31 := u5x1 h.g16.c3198 (neg2 b80) b55 b62 b35
  have b52 : ¬ v 52 := u5x0 h.g43.c7750 b20 b34 b82 b89
  have b3 : v 3 := u4x0 h.g4.c469 b52 b59 b66
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d11093 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 35 ∨ v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11083 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11091 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11085 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b33 : v 33 := u9x0 (d11031 v h) b35 b34 b43 b42 (neg2 b56) (neg2 b85) b47 b70
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b78 : v 78 := u7x0 (d11092 v h) (neg2 b40) b35 b42 (neg2 b7) b70 (neg2 b48)
  have b91 : ¬ v 91 := u8x1 (d9422 v h) b35 (neg2 b78) b1 b62 b42 b36 (neg2 b85)
  have b55 : v 55 := u14x0 (d11078 v h) (neg2 b40) (neg2 b33) b91 b35 b34 (neg2 b41) (neg2 b78) b43 b42 b36 b47 b6 b70
  have b83 : ¬ v 83 := u7x0 (d11089 v h) b91 b35 b34 (neg2 b85) b42 b36
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  exact u4x4 h.g40.c7365 (neg2 b63) b47 (neg2 b75) b83

theorem d11094 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 75 ∨ ¬ v 85 ∨ v 36 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  exact u4x4 h.g40.c7371 (neg2 b63) b47 (neg2 b75) b40

theorem d11095 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u5x0 (d11083 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b34 : ¬ v 34 := u5x0 (d11085 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11091 v h) b42 (neg2 b7) b70 (neg2 b48)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b40 : v 40 := u6x0 (d11094 v h) (neg2 b75) (neg2 b85) b36 b47 b70
  have b35 : v 35 := u6x1 (d11093 v h) (neg2 b40) b42 (neg2 b7) b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b63 : ¬ v 63 := u5x0 (d11046 v h) (neg2 b75) b33 b34 b47
  have b55 : ¬ v 55 := u5x2 h.g21.c3826 (neg2 b85) b36 b63 b70
  have b28 : ¬ v 28 := u8x0 (d11037 v h) b63 (neg2 b35) (neg2 b29) (neg2 b85) (neg2 b7) (neg2 b5) b70
  have b84 : ¬ v 84 := u4x0 h.g14.c2820 b28 b55 b62
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b83 : ¬ v 83 := u4x2 h.g43.c7807 (neg2 b54) b34 b89
  exact u5x5 h.g40.c7309 (neg2 b61) b33 (neg2 b75) b83 b90

theorem d11096 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 (d11056 v h) (neg2 b7) b70 (neg2 b48)
  have b42 : v 42 := u4x0 (d11095 v h) (neg2 b7) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b85 : ¬ v 85 := u5x0 h.g22.c3841 b36 b40 b41 b70
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b43 : v 43 := u5x4 h.g30.c4968 (neg2 b64) b1 (neg2 b71) b36
  have b50 : ¬ v 50 := u5x0 h.g27.c4588 b1 (neg2 b71) b36 b89
  have b57 : ¬ v 57 := u5x0 h.g29.c4768 b1 b76 b36 b90
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d11097 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 41 ∨ v 29 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b83 : v 83 := u5x3 h.g29.c4781 (neg2 b57) b1 b29 (neg2 b85)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  exact u4x4 h.g22.c3967 (neg2 b90) b41 (neg2 b55) b70

theorem d11098 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b6 : v 6 := u7x0 (d11097 v h) b41 b29 b35 b42 b7 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b63 : v 63 := u5x3 h.g18.c3349 (neg2 b85) b29 b33 b70
  have b61 : ¬ v 61 := u5x3 h.g18.c3354 (neg2 b85) b29 b33 b35
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b82 : ¬ v 82 := u6x1 (d11024 v h) b33 b29 (neg2 b85) b47 b70
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b54 : ¬ v 54 := u4x0 h.g28.c4700 b29 b82 (neg2 b85)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b84 : ¬ v 84 := u4x0 h.g7.c879 b7 b55 (neg2 b57)
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b68 : ¬ v 68 := u5x0 h.g30.c5060 b29 b77 b84 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g30.c4970 b1 b29 b84 (neg2 b85)
  have b27 : v 27 := u4x1 h.g14.c2797 (neg2 b83) b55 b69
  have b20 : v 20 := u4x1 h.g11.c2149 (neg2 b83) b55 b69
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b21 : ¬ v 21 := u4x2 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b49)
  have b46 : v 46 := u4x1 h.g36.c6681 (neg2 b56) b75 b82
  have b60 : ¬ v 60 := u4x2 h.g12.c2407 b22 b26 b64
  have b18 : v 18 := u4x0 h.g10.c1812 b19 b60 b21
  exact u4x4 h.g2.c311 (neg2 b18) (neg2 b46) (neg2 b20) (neg2 b48)

theorem d11099 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ v 6 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 35 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b31 : v 31 := u4x0 h.g16.c3114 b33 b34 b35
  have b30 : v 30 := u4x0 h.g15.c3087 b33 b34 b35
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d11100 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 40 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u7x0 (d11098 v h) (neg2 b40) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b36 : ¬ v 36 := u9x0 (d11099 v h) (neg2 b29) b6 b34 (neg2 b40) (neg2 b43) b35 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d11101 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 36 ∨ v 69 ∨ v 68 ∨ v 47 ∨ v 34 ∨ ¬ v 43 ∨ ¬ v 85 ∨ v 35 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u5x1 h.g18.c3357 (neg2 b85) b33 b34 b35
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  exact u4x4 h.g36.c6687 (neg2 b56) b46 b75 b39

theorem d11102 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 41 ∨ v 47 ∨ v 34 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b82 : v 82 := u5x3 h.g27.c4592 (neg2 b50) b1 b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  exact u5x5 h.g40.c7358 (neg2 b63) b47 b76 (neg2 b82) (neg2 b89)

theorem d11103 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ v 69 ∨ v 68 ∨ v 47 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 85 ∨ v 35 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : v 33 := u10x0 (d11101 v h) (neg2 b36) b69 b68 b47 b34 (neg2 b43) (neg2 b85) b35 b70
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d11104 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b34 : ¬ v 34 := u7x0 (d11098 v h) (neg2 b40) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u7x0 (d11100 v h) (neg2 b40) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b29 : v 29 := u8x0 (d11102 v h) b41 b47 b34 b35 b42 b7 b70
  have b36 : ¬ v 36 := u11x0 (d11103 v h) (neg2 b29) b69 b68 b47 b34 (neg2 b40) (neg2 b43) (neg2 b85) b35 b70
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b56 : v 56 := u5x2 h.g21.c3825 (neg2 b85) b36 b41 b42
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  exact u5x5 h.g24.c4234 (neg2 b75) b47 (neg2 b56) (neg2 b63) b68

theorem d11105 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u6x0 (d11104 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b6 : ¬ v 6 := u7x0 (d10795 v h) b40 b29 (neg2 b34) (neg2 b85) b70 (neg2 b48)
  have b41 : v 41 := u7x1 (d11097 v h) b6 b29 b35 b42 b7 b70
  exact u4x4 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41) (neg2 b48)

theorem d11106 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 6 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u6x0 (d11105 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b40 : ¬ v 40 := u6x0 (d11104 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b38 : v 38 := u4x0 h.g20.c3600 b40 b41 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b64 : ¬ v 64 := u5x0 h.g44.c7891 b6 b34 b41 b91
  have b62 : ¬ v 62 := u5x0 h.g40.c7327 b40 b76 b83 b90
  have b57 : ¬ v 57 := u5x0 h.g29.c4763 b1 b76 b83 (neg2 b85)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b81 : ¬ v 81 := u5x0 h.g26.c4393 b46 (neg2 b56) b62 b69
  have b24 : v 24 := u4x0 h.g33.c5862 b31 b81 b45
  exact u4x4 h.g3.c338 (neg2 b22) (neg2 b36) (neg2 b24) (neg2 b38)

theorem d11107 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u6x0 (d11105 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u6x0 (d11104 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b36 : ¬ v 36 := u7x0 (d11106 v h) b6 (neg2 b43) b35 b42 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d11108 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u6x0 (d11107 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b34 : ¬ v 34 := u6x0 (d11105 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u6x0 (d11104 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b29 : v 29 := u8x0 (d11102 v h) b41 b47 b34 b35 b42 b7 b70
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b33 : v 33 := u10x0 (d11101 v h) (neg2 b36) b69 b68 b47 b34 (neg2 b43) (neg2 b85) b35 b70
  have b81 : ¬ v 81 := u5x0 h.g25.c4384 b46 b55 b62 b69
  have b74 : ¬ v 74 := u5x0 h.g24.c4213 b46 b47 b61 b68
  exact u7x7 (d9501 v h) b74 b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)

theorem d11109 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u6x0 (d11104 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u6x0 (d11105 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u6x0 (d11107 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b36 : ¬ v 36 := u6x0 (d11108 v h) (neg2 b43) b35 b42 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b75 : ¬ v 75 := u6x1 (d11094 v h) b40 (neg2 b85) b36 b47 b70
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b84 : ¬ v 84 := u4x0 h.g7.c879 b7 b55 (neg2 b57)
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b26 : ¬ v 26 := u5x1 (d9154 v h) b68 (neg2 b76) (neg2 b5) b54
  have b82 : ¬ v 82 := u5x0 h.g26.c4423 b47 (neg2 b56) (neg2 b63) b69
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b46 : v 46 := u4x1 h.g36.c6681 (neg2 b56) b75 b82
  have b4 : v 4 := u5x1 h.g5.c609 (neg2 b74) b54 (neg2 b57) b7
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d11110 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 6 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b41 : v 41 := u7x1 (d11097 v h) b6 b29 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  exact u6x6 (d11024 v h) b33 (neg2 b82) b29 (neg2 b85) b47 b70

theorem d11113 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ v 33 ∨ ¬ v 56 ∨ v 6 ∨ v 43 ∨ ¬ v 85 ∨ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b82 : v 82 := u5x3 h.g28.c4745 (neg2 b56) b43 (neg2 b71) (neg2 b85)
  have b61 : v 61 := u5x3 h.g24.c4123 (neg2 b71) b43 (neg2 b56) b68
  exact u5x5 h.g17.c3264 (neg2 b82) b33 (neg2 b54) (neg2 b61) b35

theorem d11114 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 33 ∨ v 41 ∨ v 6 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b71 : ¬ v 71 := u9x0 (d11113 v h) b68 b33 (neg2 b56) b6 b43 (neg2 b85) b35 b7
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b57 : ¬ v 57 := u5x0 h.g48.c8377 b7 b35 b42 b90
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b76 : ¬ v 76 := u5x2 h.g44.c7882 (neg2 b64) b6 b41 b91
  have b77 : v 77 := u5x2 h.g44.c7873 (neg2 b64) b6 b41 b91
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  exact u4x4 h.g47.c8296 (neg2 b54) b35 b42 b89

theorem d11115 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u8x0 (d11110 v h) b6 (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b55 : v 55 := u9x0 (d11114 v h) b33 b41 b6 b43 b35 b42 b7 b70
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b77 : ¬ v 77 := u4x0 h.g21.c3807 b42 (neg2 b55) b41
  have b63 : v 63 := u6x3 (d10960 v h) (neg2 b89) b41 (neg2 b29) (neg2 b36) b70
  have b64 : ¬ v 64 := u5x0 h.g44.c7873 b6 b77 b41 b91
  exact u4x4 h.g23.c4018 b43 (neg2 b56) (neg2 b63) b64

theorem d11116 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 33 ∨ v 47 ∨ v 43 ∨ ¬ v 85 ∨ v 35 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b82 : ¬ v 82 := u6x1 (d11024 v h) b33 b29 (neg2 b85) b47 b70
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  exact u4x4 h.g28.c4755 (neg2 b56) b43 b29 b82

theorem d11117 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 77 ∨ v 50 ∨ v 57 ∨ v 61 ∨ ¬ v 36 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u4x2 h.g11.c2001 (neg2 b77) b21 b61
  have b15 : v 15 := u4x0 h.g10.c1740 b50 b57 b21
  exact u4x4 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b19) (neg2 b40)

theorem d11118 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11115 v h) (neg2 b36) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b63 : v 63 := u6x3 (d10960 v h) (neg2 b89) b41 (neg2 b29) (neg2 b36) b70
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b71 : ¬ v 71 := u5x2 h.g28.c4745 (neg2 b56) b43 b82 (neg2 b85)
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b68 : v 68 := u5x4 h.g24.c4231 (neg2 b75) b47 (neg2 b56) b61
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b84 : v 84 := u4x2 h.g37.c7021 (neg2 b68) b32 b91
  have b39 : v 39 := u4x2 h.g37.c7027 (neg2 b68) b32 b91
  have b26 : v 26 := u4x1 h.g14.c2974 (neg2 b89) (neg2 b60) b70
  have b28 : v 28 := u4x1 h.g14.c2823 (neg2 b84) b55 (neg2 b60)
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b74 : v 74 := u4x1 h.g43.c7658 b27 b41 (neg2 b90)
  have b69 : v 69 := u4x3 h.g14.c2797 (neg2 b83) b27 b55
  have b50 : ¬ v 50 := u5x2 h.g5.c615 (neg2 b74) b4 b61 b7
  have b77 : v 77 := u4x2 h.g45.c8008 (neg2 b69) b41 b91
  have b21 : v 21 := u7x0 (d11117 v h) (neg2 b77) b50 b57 b61 (neg2 b36) (neg2 b40)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x0 h.g2.c251 (neg2 b26) (neg2 b21) (neg2 b28)
  exact u4x4 h.g12.c2329 (neg2 b89) b19 b20 b70

theorem d11119 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 69 ∨ v 89 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b27 : v 27 := u4x1 h.g14.c2797 (neg2 b83) b55 b69
  have b13 : v 13 := u4x1 h.g9.c1501 (neg2 b83) b55 b69
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b14 : ¬ v 14 := u4x2 h.g2.c231 (neg2 b13) (neg2 b48) (neg2 b49)
  have b82 : ¬ v 82 := u4x2 h.g39.c7188 b26 b33 b47
  have b81 : v 81 := u4x2 h.g39.c7185 b26 b33 b47
  have b60 : ¬ v 60 := u5x3 h.g14.c2866 (neg2 b85) b22 b26 b70
  have b57 : v 57 := u4x2 h.g12.c2406 b22 b26 b28
  have b53 : ¬ v 53 := u5x0 h.g47.c8269 b28 b35 b42 b89
  have b11 : v 11 := u4x0 h.g8.c1146 b53 b60 b14
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b4 : v 4 := u5x1 h.g6.c798 (neg2 b81) b55 (neg2 b57) b7
  have b32 : v 32 := u4x0 h.g16.c3135 b33 b60 b35
  have b84 : ¬ v 84 := u4x0 h.g7.c879 b7 b55 (neg2 b57)
  exact u9x9 (d8939 v h) (neg2 b11) b47 (neg2 b75) (neg2 b32) (neg2 b29) b55 (neg2 b4) b84 (neg2 b85)

theorem d11120 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 56 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11115 v h) (neg2 b36) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b89 : ¬ v 89 := u10x0 (d11118 v h) b55 (neg2 b56) (neg2 b36) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b83 : ¬ v 83 := u11x0 (d11119 v h) b69 b89 b55 (neg2 b56) (neg2 b6) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b71 : ¬ v 71 := u5x0 h.g4.c525 b1 b54 b61 b7
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b26 : v 26 := u5x1 h.g40.c7293 (neg2 b60) b33 b83 b47
  have b22 : v 22 := u5x1 h.g29.c4845 (neg2 b60) b76 b83 b43
  exact u4x4 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b26) (neg2 b40)

theorem d11121 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 29 ∨ v 33 ∨ v 41 ∨ v 47 ∨ ¬ v 36 ∨ ¬ v 40 ∨ v 43 ∨ v 91 ∨ v 35 ∨ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b63 : v 63 := u6x3 (d10960 v h) (neg2 b89) b41 (neg2 b29) (neg2 b36) b70
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  exact u5x5 h.g34.c6265 (neg2 b64) b3 b31 b84 b91

theorem d11122 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11115 v h) (neg2 b36) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b55 : ¬ v 55 := u13x0 (d11121 v h) (neg2 b29) b33 b41 b47 (neg2 b36) (neg2 b40) b43 b91 b35 b42 (neg2 b5) b70
  have b56 : ¬ v 56 := u9x1 (d11120 v h) b55 (neg2 b36) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b71 : ¬ v 71 := u5x2 h.g30.c4961 (neg2 b64) b1 b84 (neg2 b85)
  have b77 : v 77 := u5x2 h.g30.c4952 (neg2 b64) b1 b84 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b4 : v 4 := u5x1 h.g37.c6913 (neg2 b64) b32 b84 b91
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d11123 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u7x0 (d11122 v h) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  exact u9x9 (d11084 v h) b33 (neg2 b75) b35 (neg2 b76) b62 b42 b47 b6 b70

theorem d11124 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d11122 v h) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u7x0 (d11123 v h) (neg2 b40) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b57 : ¬ v 57 := u5x3 h.g7.c913 (neg2 b85) b1 (neg2 b50) b70
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b61 : ¬ v 61 := u4x2 h.g18.c3460 (neg2 b89) b33 b70
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  exact u4x4 h.g6.c696 (neg2 b77) b7 (neg2 b50) b61

theorem d11125 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 33 ∨ v 6 ∨ v 40 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b55 : v 55 := u9x0 (d11114 v h) b33 b41 b6 b43 b35 b42 b7 b70
  exact u4x4 h.g47.c8323 (neg2 b55) b42 b35 b89

theorem d11126 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 36 ∨ v 6 ∨ v 40 ∨ ¬ v 34 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b71 : ¬ v 71 := u9x0 (d11113 v h) b68 b33 (neg2 b56) b6 b43 (neg2 b85) b35 b7
  have b41 : v 41 := u9x0 (d11125 v h) b33 b6 b40 b43 b35 b42 b7 b70
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  exact u5x5 h.g48.c8377 (neg2 b57) b7 b35 b42 b90

theorem d11127 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ v 6 ∨ v 40 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b57 : ¬ v 57 := u5x0 h.g48.c8377 b7 b35 b42 b90
  have b64 : ¬ v 64 := u5x0 h.g44.c7873 b6 b77 b41 b91
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d11128 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 6 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b40 : ¬ v 40 := u6x0 (d11124 v h) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b33 : v 33 := u10x0 (d11126 v h) (neg2 b36) b6 b40 (neg2 b34) b43 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b41 : v 41 := u9x0 (d11127 v h) b47 b6 b40 b43 b35 b42 b7 b70
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b76 : ¬ v 76 := u4x1 h.g42.c7583 b6 (neg2 b83) (neg2 b90)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  exact u4x4 h.g26.c4429 (neg2 b82) b47 b62 b69

theorem d11129 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : ¬ v 40 := u6x0 (d11124 v h) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b36 : ¬ v 36 := u7x0 (d11128 v h) b6 (neg2 b34) b35 b42 b70 (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g23.c4009 b43 b50 (neg2 b63)
  have b47 : v 47 := u6x4 (d11094 v h) b40 (neg2 b75) (neg2 b85) b36 b70
  have b84 : v 84 := u8x2 (d11034 v h) (neg2 b64) (neg2 b76) b40 b35 b42 (neg2 b85) b6
  exact u6x6 (d10284 v h) (neg2 b34) b62 (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)

theorem d11130 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u6x0 (d11124 v h) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u6x0 (d11129 v h) (neg2 b34) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u7x2 (d10795 v h) (neg2 b6) b40 (neg2 b34) (neg2 b85) b70 (neg2 b48)
  have b36 : v 36 := u6x3 (d9910 v h) b40 (neg2 b85) b33 b47 b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  exact u8x8 (d11050 v h) b33 b35 b43 b41 b40 (neg2 b56) (neg2 b85) b47

theorem d11131 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 6 ∨ ¬ v 40 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b47 : v 47 := u10x7 (d11036 v h) b35 (neg2 b29) b34 b43 b42 (neg2 b85) (neg2 b36) b6 b70
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b55 : v 55 := u9x0 (d11114 v h) b33 b41 b6 b43 b35 b42 b7 b70
  exact u6x6 (d10540 v h) b41 (neg2 b55) b34 (neg2 b36) (neg2 b29) b70

theorem d11132 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 40 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b36 : ¬ v 36 := u7x0 (d11131 v h) b6 (neg2 b40) b35 b42 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d11133 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ v 41 ∨ v 47 ∨ ¬ v 40 ∨ v 34 ∨ v 43 ∨ v 91 ∨ ¬ v 85 ∨ v 35 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b63 : ¬ v 63 := u9x5 (d10585 v h) b41 b91 b34 b43 b42 (neg2 b36) (neg2 b29) b70
  have b56 : ¬ v 56 := u9x5 (d11031 v h) b33 b35 b34 b43 b42 (neg2 b85) b47 b70
  exact u5x5 h.g7.c901 (neg2 b85) b1 b56 b63 b70

theorem d11134 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u6x0 (d11132 v h) (neg2 b40) b35 b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b29 : v 29 := u8x0 (d11102 v h) b41 b47 b34 b35 b42 b7 b70
  have b36 : ¬ v 36 := u12x0 (d11133 v h) (neg2 b29) b41 b47 (neg2 b40) b34 b43 b91 (neg2 b85) b35 b42 b70
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  exact u4x4 h.g24.c4243 (neg2 b75) b47 (neg2 b63) b68

theorem d11137 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 56 ∨ v 6 ∨ v 40 ∨ v 34 ∨ v 43 ∨ v 91 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u4x2 h.g42.c7589 b6 b34 (neg2 b90)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b75 : v 75 := u4x2 h.g28.c4740 (neg2 b56) b43 (neg2 b78)
  have b62 : ¬ v 62 := u5x3 h.g20.c3741 (neg2 b75) b40 b54 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  exact u5x5 h.g25.c4312 (neg2 b78) b43 (neg2 b56) b62 b69

theorem d11138 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 40 ∨ v 34 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b90 : ¬ v 90 := u9x0 (d11137 v h) (neg2 b56) b6 b40 b34 b43 b91 b42 b70
  have b57 : ¬ v 57 := u5x0 h.g48.c8377 b7 b35 b42 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b84 : v 84 := u5x3 h.g44.c7885 (neg2 b64) b6 b34 b91
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  exact u4x4 h.g30.c4926 (neg2 b63) b43 b76 b83

theorem d11139 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 36 ∨ v 47 ∨ v 40 ∨ v 34 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b29 : v 29 := u8x0 (d11102 v h) b41 b47 b34 b35 b42 b7 b70
  have b63 : ¬ v 63 := u9x5 (d10585 v h) b41 b91 b34 b43 b42 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  have b82 : ¬ v 82 := u5x0 h.g26.c4411 b47 b55 b62 b69
  exact u5x5 h.g28.c4736 (neg2 b56) b43 b75 b82 (neg2 b85)

theorem d11140 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 47 ∨ v 40 ∨ v 34 ∨ v 43 ∨ ¬ v 85 ∨ v 35 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u9x5 (d11031 v h) b33 b35 b34 b43 b42 (neg2 b85) b47 b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  exact u5x5 h.g7.c901 (neg2 b85) b1 b56 b63 b70

theorem d11141 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 47 ∨ v 40 ∨ v 34 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b57 : ¬ v 57 := u5x3 h.g7.c913 (neg2 b85) b1 (neg2 b50) b70
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  exact u4x4 h.g7.c885 (neg2 b84) b7 (neg2 b50) b62

theorem d11142 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 54 ∨ ¬ v 56 ∨ ¬ v 36 ∨ v 47 ∨ v 40 ∨ v 34 ∨ v 43 ∨ v 35 ∨ v 42 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : v 41 := u10x0 (d11139 v h) (neg2 b36) b47 b40 b34 b43 b35 b42 b7 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b76 : v 76 := u5x2 h.g29.c4764 (neg2 b57) b1 b83 b43
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b26 : ¬ v 26 := u5x1 (d9154 v h) b68 (neg2 b76) (neg2 b5) b54
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d11143 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 82 ∨ v 62 ∨ ¬ v 76 ∨ ¬ v 63 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b21 : ¬ v 21 := u6x4 (d9443 v h) b54 (neg2 b76) (neg2 b63) b68 (neg2 b49)
  have b20 : v 20 := u4x1 h.g11.c1960 (neg2 b76) b54 b68
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  exact u4x4 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6) (neg2 b20)

theorem d11144 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 50 ∨ ¬ v 76 ∨ v 57 ∨ v 54 ∨ ¬ v 41 ∨ ¬ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u4x1 h.g11.c1962 (neg2 b76) b54 b21
  have b15 : v 15 := u4x0 h.g10.c1740 b50 b57 b21
  exact u4x4 h.g2.c278 (neg2 b15) (neg2 b36) (neg2 b20) (neg2 b41)

theorem d11145 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 77 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d11146 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 90 ∨ ¬ v 56 ∨ ¬ v 36 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d11134 v h) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b57 : ¬ v 57 := u13x0 (d11142 v h) b54 (neg2 b56) (neg2 b36) b47 b40 b34 b43 b35 b42 b7 (neg2 b5) b70
  have b41 : v 41 := u10x0 (d11139 v h) (neg2 b36) b47 b40 b34 b43 b35 b42 b7 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b89 : v 89 := u13x0 (d10586 v h) b35 (neg2 b41) b91 b34 b43 b42 b7 (neg2 b63) b57 (neg2 b85) (neg2 b36) (neg2 b48)
  have b69 : v 69 := u7x1 (d11052 v h) (neg2 b63) b43 b40 (neg2 b56) (neg2 b85) b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b68 : v 68 := u9x0 (d11143 v h) (neg2 b82) b62 (neg2 b76) (neg2 b63) b54 (neg2 b6) (neg2 b49) (neg2 b5)
  have b84 : v 84 := u4x2 h.g45.c7994 (neg2 b68) b34 (neg2 b90)
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : v 19 := u4x1 h.g12.c2329 (neg2 b89) b20 b70
  have b26 : ¬ v 26 := u7x0 (d11145 v h) (neg2 b19) (neg2 b21) (neg2 b77) b54 (neg2 b6) (neg2 b5)
  have b22 : ¬ v 22 := u6x2 (d9654 v h) (neg2 b89) b26 b70 b40 (neg2 b36)
  have b27 : v 27 := u4x2 h.g14.c2977 (neg2 b89) b26 b70
  exact u7x7 (d9323 v h) b50 b57 (neg2 b63) b43 (neg2 b48) b22 (neg2 b27)

theorem d11147 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 77 ∨ v 50 ∨ v 54 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 47 ∨ ¬ v 6 ∨ v 40 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  have b21 : ¬ v 21 := u7x2 (d11145 v h) (neg2 b26) (neg2 b19) (neg2 b77) b54 (neg2 b6) (neg2 b5)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11148 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 82 ∨ v 62 ∨ ¬ v 77 ∨ v 68 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  have b20 : v 20 := u5x3 h.g11.c1987 (neg2 b77) b21 b54 b68
  exact u4x4 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6) (neg2 b20)

theorem d11149 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 56 ∨ ¬ v 36 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d11134 v h) b35 b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u9x0 (d11141 v h) b47 b40 b34 b43 b35 b42 b7 b70
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b33 : v 33 := u9x0 (d11140 v h) b47 b40 b34 b43 (neg2 b85) b35 b42 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b57 : ¬ v 57 := u13x0 (d11142 v h) b54 (neg2 b56) (neg2 b36) b47 b40 b34 b43 b35 b42 b7 (neg2 b5) b70
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b63 : ¬ v 63 := u8x0 (d11146 v h) (neg2 b90) (neg2 b56) (neg2 b36) b35 b42 b70 (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b77 : v 77 := u5x2 h.g30.c4952 (neg2 b64) b1 b84 (neg2 b85)
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b75 : ¬ v 75 := u10x0 (d11147 v h) (neg2 b77) b50 b54 (neg2 b29) (neg2 b33) b47 (neg2 b6) b40 (neg2 b5)
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b21 : v 21 := u8x0 (d11148 v h) (neg2 b82) b62 (neg2 b77) b68 b54 (neg2 b6) (neg2 b5)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b80 : v 80 := u4x2 h.g42.c7643 b20 b34 (neg2 b90)
  have b31 : v 31 := u5x1 h.g16.c3198 (neg2 b80) b55 b62 b35
  have b3 : v 3 := u5x1 h.g6.c768 (neg2 b80) b55 b62 b7
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d11150 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 36 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d11134 v h) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b90 : ¬ v 90 := u7x0 (d11149 v h) (neg2 b56) (neg2 b36) b35 b42 b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  exact u4x4 h.g26.c4429 (neg2 b82) b47 b62 b69

theorem d11151 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d11134 v h) b35 b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u9x0 (d11141 v h) b47 b40 b34 b43 b35 b42 b7 b70
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b33 : v 33 := u9x0 (d11140 v h) b47 b40 b34 b43 (neg2 b85) b35 b42 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b41 : v 41 := u10x0 (d11139 v h) (neg2 b36) b47 b40 b34 b43 b35 b42 b7 b70
  have b56 : ¬ v 56 := u6x0 (d11150 v h) (neg2 b36) b35 b42 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c904 (neg2 b85) b1 b56 b70
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b89 : v 89 := u13x0 (d10586 v h) b35 (neg2 b41) b91 b34 b43 b42 b7 (neg2 b63) b57 (neg2 b85) (neg2 b36) (neg2 b48)
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b84 : v 84 := u5x3 h.g30.c4952 (neg2 b64) b1 b77 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b15 : v 15 := u5x1 h.g11.c2203 (neg2 b85) b56 b20 b70
  have b19 : v 19 := u4x1 h.g12.c2329 (neg2 b89) b20 b70
  exact u4x4 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19) (neg2 b33)

theorem d11152 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b43 : ¬ v 43 := u5x0 (d11109 v h) b35 b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11130 v h) b35 b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d11134 v h) b35 b42 b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b36 : ¬ v 36 := u5x0 (d11151 v h) b35 b42 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b75 : ¬ v 75 := u6x1 (d11094 v h) b40 (neg2 b85) b36 b47 b70
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  exact u5x5 h.g28.c4742 (neg2 b56) b43 b75 b36 (neg2 b85)

theorem d11153 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 6 ∨ ¬ v 43 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b36 : ¬ v 36 := u4x0 h.g4.c425 (neg2 b43) (neg2 b41) (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  exact u6x6 (d10856 v h) b90 (neg2 b71) b7 b29 b36 b42

theorem d11154 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 43 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u6x0 (d11153 v h) b6 (neg2 b43) b42 b70 (neg2 b48)
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  exact u5x5 h.g44.c7891 (neg2 b64) b6 b34 b41 b91

theorem d11155 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 71 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 34 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b57 : ¬ v 57 := u5x3 h.g4.c528 (neg2 b71) b1 b54 b7
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g12.c2406 b22 b26 b57 b28

theorem d11157 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 36 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d11158 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 33 ∨ ¬ v 54 ∨ ¬ v 56 ∨ v 46 ∨ v 90 ∨ ¬ v 71 ∨ v 77 ∨ v 85 ∨ v 41 ∨ v 47 ∨ v 29 ∨ ¬ v 40 ∨ v 34 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b78 : ¬ v 78 := u5x3 h.g30.c4963 (neg2 b64) b1 (neg2 b71) b91
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b75 : ¬ v 75 := u5x0 h.g24.c4231 b47 (neg2 b56) b61 b68
  have b39 : v 39 := u4x3 h.g36.c6687 (neg2 b56) b46 b75
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b32 : ¬ v 32 := u4x0 h.g3.c394 (neg2 b39) (neg2 b33) (neg2 b40)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d11159 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 55 ∨ ¬ v 33 ∨ v 68 ∨ ¬ v 89 ∨ v 90 ∨ v 47 ∨ ¬ v 6 ∨ v 29 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b63 : ¬ v 63 := u4x2 h.g24.c4243 (neg2 b75) b47 b68
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  exact u4x4 h.g14.c2799 (neg2 b83) b27 b55 b28

theorem d11160 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11154 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b36 : v 36 := u8x5 (d10836 v h) b41 (neg2 b71) b7 b29 b34 b42 b70
  have b46 : ¬ v 46 := u8x0 (d11157 v h) (neg2 b36) b85 (neg2 b6) (neg2 b43) (neg2 b35) (neg2 b49) (neg2 b48)
  have b90 : ¬ v 90 := u8x0 (d11155 v h) (neg2 b71) b41 (neg2 b6) (neg2 b43) b34 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b91 : v 91 := u15x0 (d11158 v h) (neg2 b33) (neg2 b54) (neg2 b56) b46 b90 (neg2 b71) b77 b85 b41 b47 b29 (neg2 b40) b34 (neg2 b5)
  have b55 : ¬ v 55 := u4x2 h.g22.c3996 (neg2 b91) b42 b41
  have b75 : ¬ v 75 := u12x0 (d11159 v h) b55 (neg2 b33) b68 (neg2 b89) b90 b47 (neg2 b6) b29 (neg2 b35) (neg2 b5) b70
  have b39 : v 39 := u4x3 h.g36.c6687 (neg2 b56) b46 b75
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b32 : ¬ v 32 := u4x0 h.g3.c394 (neg2 b39) (neg2 b33) (neg2 b40)
  have b78 : v 78 := u4x2 h.g35.c6454 b4 b32 b85
  have b88 : ¬ v 88 := u5x0 h.g18.c3427 b32 (neg2 b54) b34 b70
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : v 22 := u4x0 h.g27.c4567 b29 (neg2 b78) b88
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d11161 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11154 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b36 : v 36 := u8x5 (d10836 v h) b41 (neg2 b71) b7 b29 b34 b42 b70
  have b46 : ¬ v 46 := u8x0 (d11157 v h) (neg2 b36) b85 (neg2 b6) (neg2 b43) (neg2 b35) (neg2 b49) (neg2 b48)
  have b90 : ¬ v 90 := u8x0 (d11155 v h) (neg2 b71) b41 (neg2 b6) (neg2 b43) b34 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b83 : v 83 := u5x3 h.g29.c4870 (neg2 b61) b29 b76 b90
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b55 : ¬ v 55 := u9x0 (d11000 v h) b78 (neg2 b40) b41 (neg2 b43) b42 b85 (neg2 b36) (neg2 b5)
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b69 : v 69 := u5x4 h.g17.c3277 (neg2 b83) b34 b55 b62
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b39 : v 39 := u4x1 h.g38.c7038 (neg2 b69) b77 b46
  have b64 : ¬ v 64 := u5x0 h.g37.c6897 b4 b77 b84 b46
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33) (neg2 b40)

theorem d11162 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 91 ∨ ¬ v 33 ∨ ¬ v 64 ∨ v 77 ∨ ¬ v 40 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b40)
  exact u5x5 h.g37.c6901 (neg2 b64) b4 b77 b39 b91

theorem d11163 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11154 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b36 : v 36 := u8x5 (d10836 v h) b41 (neg2 b71) b7 b29 b34 b42 b70
  have b90 : ¬ v 90 := u8x0 (d11155 v h) (neg2 b71) b41 (neg2 b6) (neg2 b43) b34 b70 (neg2 b48)
  have b54 : v 54 := u7x0 (d11161 v h) b85 (neg2 b43) (neg2 b40) b42 b70 (neg2 b48)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b56 : ¬ v 56 := u8x1 (d11160 v h) (neg2 b54) b85 (neg2 b43) (neg2 b40) b42 b70 (neg2 b48)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3985 b42 b56 b41 b70
  have b78 : ¬ v 78 := u5x3 h.g30.c4963 (neg2 b64) b1 (neg2 b71) b91
  have b84 : v 84 := u5x3 h.g30.c4969 (neg2 b64) b1 b29 b91
  have b55 : ¬ v 55 := u9x0 (d11000 v h) b78 (neg2 b40) b41 (neg2 b43) b42 b85 (neg2 b36) (neg2 b5)
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b32 : ¬ v 32 := u7x0 (d11162 v h) b91 (neg2 b33) (neg2 b64) b77 (neg2 b40) (neg2 b5)
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  have b39 : v 39 := u4x1 h.g37.c6865 (neg2 b62) b32 b90
  exact u4x4 h.g0.c100 (neg2 b4) (neg2 b39) (neg2 b5) (neg2 b40)

theorem d11164 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 76 ∨ ¬ v 85 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 34 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  exact u5x5 h.g14.c2863 (neg2 b85) b22 b26 b63 b70

theorem d11165 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 62 ∨ v 77 ∨ ¬ v 56 ∨ ¬ v 33 ∨ ¬ v 85 ∨ v 41 ∨ v 47 ∨ v 29 ∨ ¬ v 43 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b50 : ¬ v 50 := u5x0 h.g27.c4592 b1 b29 b82 (neg2 b85)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d11162 v h) b91 (neg2 b33) (neg2 b64) b77 (neg2 b40) (neg2 b5)
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d11166 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b6 : v 6 := u5x0 (d11154 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b85 : v 85 := u6x0 (d11163 v h) (neg2 b43) (neg2 b40) b42 b70 (neg2 b48)
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b90 : ¬ v 90 := u9x0 (d11164 v h) b76 (neg2 b85) b41 (neg2 b6) (neg2 b43) b34 b70 (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b91 : v 91 := u15x0 (d11165 v h) b62 b77 (neg2 b56) (neg2 b33) (neg2 b85) b41 b47 b29 (neg2 b43) (neg2 b40) b34 b42 b7 (neg2 b5)
  have b55 : ¬ v 55 := u4x2 h.g22.c3996 (neg2 b91) b42 b41
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b64 : ¬ v 64 := u5x0 h.g30.c4970 b1 b29 b84 (neg2 b85)
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b82 : v 82 := u5x3 h.g27.c4592 (neg2 b50) b1 b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b75 : v 75 := u5x2 h.g46.c8171 (neg2 b50) b7 b42 (neg2 b91)
  exact u5x5 h.g40.c7366 (neg2 b63) b47 (neg2 b75) (neg2 b82) b90

theorem d11167 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 6 ∨ v 43 ∨ v 34 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  exact u3x3 (d10871 v h) (neg2 b71) (neg2 b78) b43

theorem d11168 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 41 ∨ v 50 ∨ ¬ v 85 ∨ v 6 ∨ v 34 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b55 : v 55 := u7x0 (d10800 v h) b90 b50 b6 b7 b29 (neg2 b85)
  have b91 : v 91 := u5x4 h.g44.c7891 (neg2 b64) b6 b34 b41
  exact u4x4 h.g22.c3996 (neg2 b91) b42 (neg2 b55) b41

theorem d11169 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 6 ∨ v 43 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b36 : v 36 := u4x0 h.g19.c3528 b50 b41 b42
  have b29 : v 29 := u8x0 (d11168 v h) b41 b50 (neg2 b85) b6 b34 b42 b7
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  exact u5x5 h.g30.c4952 (neg2 b64) b1 b77 b84 (neg2 b85)

theorem d11170 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 6 ∨ v 43 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b78 : v 78 := u4x2 h.g42.c7589 b6 b34 (neg2 b90)
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b29 : v 29 := u4x2 h.g29.c4758 (neg2 b56) b43 (neg2 b78)
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b57 : ¬ v 57 := u5x0 h.g29.c4769 b1 b76 b36 (neg2 b85)
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d11171 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 6 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u5x0 (d11166 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b90 : ¬ v 90 := u8x0 (d11170 v h) b6 b43 (neg2 b40) b34 b42 b7 b70
  have b41 : v 41 := u7x0 (d11169 v h) b6 b43 b34 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  have b38 : v 38 := u4x1 h.g34.c6388 (neg2 b69) b77 b91
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u4x1 h.g4.c434 (neg2 b38) (neg2 b41) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g3.c391 (neg2 b38) (neg2 b33) (neg2 b40)
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d11172 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 54 ∨ ¬ v 29 ∨ v 47 ∨ v 6 ∨ v 43 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u8x0 (d11170 v h) b6 b43 (neg2 b40) b34 b42 b7 b70
  have b41 : v 41 := u7x0 (d11169 v h) b6 b43 b34 b42 b7 b70
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b68 : ¬ v 68 := u4x0 h.g41.c7512 b33 (neg2 b82) b47
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b75 : ¬ v 75 := u5x0 h.g24.c4231 b47 (neg2 b56) b61 b68
  have b71 : ¬ v 71 := u5x0 h.g24.c4123 b43 (neg2 b56) b61 b68
  have b64 : v 64 := u6x2 (d11040 v h) (neg2 b26) (neg2 b41) (neg2 b40) b50 (neg2 b36)
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b84 : ¬ v 84 := u5x0 h.g7.c881 b7 b55 b6 (neg2 b64)
  exact u5x5 h.g44.c7885 (neg2 b64) b6 b34 b84 b91

theorem d11173 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 29 ∨ v 47 ∨ v 6 ∨ v 43 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u8x0 (d11170 v h) b6 b43 (neg2 b40) b34 b42 b7 b70
  have b41 : v 41 := u7x0 (d11169 v h) b6 b43 b34 b42 b7 b70
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b36 : ¬ v 36 := u11x0 (d11172 v h) (neg2 b54) (neg2 b29) b47 b6 b43 (neg2 b40) b34 b42 b7 b70
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b76 : v 76 := u5x2 h.g29.c4769 (neg2 b57) b1 b36 (neg2 b85)
  have b77 : ¬ v 77 := u5x2 h.g48.c8368 (neg2 b57) b7 b42 b90
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b64 : ¬ v 64 := u5x0 h.g30.c4957 b1 b77 b36 b91
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b89 : v 89 := u5x4 h.g43.c7795 (neg2 b54) b34 (neg2 b76) b82
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  exact u7x7 (d11068 v h) (neg2 b26) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)

theorem d11174 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11166 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b41 : v 41 := u7x0 (d11169 v h) b6 b43 b34 b42 b7 b70
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b90 : ¬ v 90 := u8x0 (d11170 v h) b6 b43 (neg2 b40) b34 b42 b7 b70
  have b29 : v 29 := u6x0 (d11171 v h) b6 (neg2 b40) b42 b70 (neg2 b48)
  have b54 : ¬ v 54 := u10x0 (d11173 v h) (neg2 b29) b47 b6 b43 (neg2 b40) b34 b42 b7 b70
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b36 : v 36 := u4x0 h.g19.c3522 b50 b57 b42
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b83 : ¬ v 83 := u5x3 h.g44.c7870 (neg2 b64) b6 b77 b91
  have b84 : v 84 := u5x3 h.g44.c7885 (neg2 b64) b6 b34 b91
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b68 : v 68 := u5x4 h.g24.c4231 (neg2 b75) b47 (neg2 b56) b61
  have b30 : v 30 := u4x0 h.g15.c3086 b33 b34 (neg2 b68)
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b44 : ¬ v 44 := u4x1 h.g3.c410 (neg2 b30) (neg2 b35) (neg2 b49)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b45 : ¬ v 45 := u4x1 h.g3.c414 (neg2 b31) (neg2 b35) (neg2 b49)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d11175 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 36 ∨ ¬ v 71 ∨ v 41 ∨ v 43 ∨ ¬ v 40 ∨ v 34 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b29 : ¬ v 29 := u4x0 h.g3.c382 (neg2 b36) (neg2 b33) (neg2 b40)
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  exact u4x4 h.g29.c4890 (neg2 b61) b29 b83 b43

theorem d11176 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 29 ∨ ¬ v 71 ∨ v 77 ∨ v 41 ∨ v 47 ∨ ¬ v 6 ∨ v 43 ∨ v 34 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b61 : v 61 := u5x3 h.g24.c4132 (neg2 b71) b43 b47 b68
  have b63 : ¬ v 63 := u5x3 h.g24.c4135 (neg2 b71) b43 b47 b68
  have b84 : v 84 := u5x3 h.g30.c4971 (neg2 b64) b1 b29 b43
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c335 (neg2 b26) (neg2 b33) (neg2 b35)
  have b91 : v 91 := u4x3 h.g45.c8008 (neg2 b69) b41 b77
  have b55 : v 55 := u4x2 h.g14.c2826 (neg2 b84) b28 b27
  exact u4x4 h.g22.c3996 (neg2 b91) b42 (neg2 b55) b41

theorem d11177 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 78 ∨ v 85 ∨ v 41 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : ¬ v 31 := u4x0 h.g3.c391 (neg2 b38) (neg2 b33) (neg2 b40)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d11178 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 55 ∨ v 90 ∨ ¬ v 71 ∨ v 77 ∨ v 41 ∨ v 47 ∨ ¬ v 6 ∨ v 43 ∨ v 34 ∨ ¬ v 35 ∨ v 42 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u13x0 (d11176 v h) b29 (neg2 b71) b77 b41 b47 (neg2 b6) b43 b34 (neg2 b35) b42 (neg2 b5) b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b57 : ¬ v 57 := u5x3 h.g4.c528 (neg2 b71) b1 b54 b7
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  exact u5x5 h.g30.c4971 (neg2 b64) b1 b29 b84 b43

theorem d11179 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 47 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 40 ∨ v 34 ∨ ¬ v 35 ∨ v 42 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b36 : v 36 := u4x3 (d10664 v h) (neg2 b71) b43 b42
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b90 : ¬ v 90 := u9x0 (d11175 v h) (neg2 b36) (neg2 b71) b41 b43 (neg2 b40) b34 b7 b70
  have b55 : ¬ v 55 := u9x0 (d11177 v h) b78 b85 b41 (neg2 b40) b34 b42 (neg2 b5) b70
  have b29 : v 29 := u15x0 (d11178 v h) b55 b90 (neg2 b71) b77 b41 b47 (neg2 b6) b43 b34 (neg2 b35) b42 b7 (neg2 b5) b70
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  exact u5x5 h.g30.c4962 (neg2 b64) b1 (neg2 b71) b84 b43

theorem d11180 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 29 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11166 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11174 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u11x0 (d11179 v h) b47 (neg2 b6) b43 (neg2 b40) b34 (neg2 b35) b42 b7 (neg2 b5) b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b63 : ¬ v 63 := u4x0 h.g40.c7359 b47 b76 (neg2 b82)
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b36 : v 36 := u5x0 (d9700 v h) (neg2 b85) b29 b43 b70
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b71 : ¬ v 71 := u9x2 (d11175 v h) (neg2 b90) (neg2 b36) b41 b43 (neg2 b40) b34 b7 b70
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b89 : ¬ v 89 := u4x0 h.g14.c2971 b26 b63 b70
  have b67 : ¬ v 67 := u5x0 h.g41.c7465 b26 b77 (neg2 b82) b91
  have b75 : ¬ v 75 := u4x1 h.g39.c7179 b26 (neg2 b82) b47
  have b60 : ¬ v 60 := u5x0 h.g39.c7275 b26 b76 b83 b47
  have b53 : ¬ v 53 := u5x0 h.g47.c8251 b28 b75 b42 b89
  have b32 : ¬ v 32 := u7x0 (d11162 v h) b91 (neg2 b33) (neg2 b64) b77 (neg2 b40) (neg2 b5)
  exact u4x4 h.g16.c3115 b32 b53 b60 b67

theorem d11181 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u5x0 (d11166 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11174 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u11x0 (d11179 v h) b47 (neg2 b6) b43 (neg2 b40) b34 (neg2 b35) b42 b7 (neg2 b5) b70
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b63 : ¬ v 63 := u4x0 h.g40.c7359 b47 b76 (neg2 b82)
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  have b90 : ¬ v 90 := u6x0 (d11180 v h) b29 (neg2 b40) b42 b70 (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  have b91 : ¬ v 91 := u4x0 h.g22.c3996 b42 (neg2 b55) b41
  exact u4x4 h.g45.c8008 (neg2 b69) b41 b77 b91

theorem d11182 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 29 ∨ ¬ v 85 ∨ v 41 ∨ v 43 ∨ ¬ v 40 ∨ v 34 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  exact u5x5 h.g7.c910 (neg2 b85) b1 (neg2 b50) b63 b70

theorem d11183 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ ¬ v 85 ∨ v 41 ∨ v 47 ∨ v 43 ∨ v 34 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b56 : v 56 := u5x2 h.g21.c3825 (neg2 b85) b36 b41 b42
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  exact u5x5 h.g24.c4234 (neg2 b75) b47 (neg2 b56) (neg2 b63) b68

theorem d11184 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11166 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11174 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b85 : v 85 := u11x0 (d11179 v h) b47 (neg2 b6) b43 (neg2 b40) b34 (neg2 b35) b42 b7 (neg2 b5) b70
  have b29 : v 29 := u5x0 (d11181 v h) (neg2 b40) b42 b70 (neg2 b48)
  have b90 : ¬ v 90 := u9x0 (d11182 v h) (neg2 b29) (neg2 b85) b41 b43 (neg2 b40) b34 b42 b70
  have b36 : v 36 := u8x0 (d11183 v h) (neg2 b85) b41 b47 b43 b34 b42 b7
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b89 : ¬ v 89 := u6x0 (d10512 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b76 : ¬ v 76 := u7x2 (d10552 v h) b41 b34 b42 (neg2 b36) (neg2 b29) b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  exact u5x5 h.g30.c4952 (neg2 b64) b1 b77 b84 (neg2 b85)

theorem d11185 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 85 ∨ v 47 ∨ v 29 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b83 : ¬ v 83 := u5x0 h.g17.c3277 b34 b55 b62 b69
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  exact u4x4 h.g29.c4888 (neg2 b61) b29 b83 b90

theorem d11186 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u5x0 (d11154 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b41 : v 41 := u9x0 (d11185 v h) b85 b47 b29 b40 b34 b42 b7 b70
  have b36 : ¬ v 36 := u4x0 h.g4.c425 (neg2 b43) (neg2 b41) (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  exact u4x4 h.g18.c3481 (neg2 b90) b34 (neg2 b54) b70

theorem d11187 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b6 : v 6 := u5x0 (d11154 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u5x0 (d11186 v h) (neg2 b43) b42 b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b82 : v 82 := u4x3 h.g36.c6681 (neg2 b56) b46 b75
  exact u4x4 h.g26.c4429 (neg2 b82) b47 b62 b69

theorem d11188 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ v 78 ∨ ¬ v 36 ∨ v 85 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b38 : v 38 := u4x0 h.g20.c3600 b40 b41 b42
  have b29 : v 29 := u9x3 (d11185 v h) b41 b85 b47 b40 b34 b42 b7 b70
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  have b3 : v 3 := u4x0 h.g33.c5806 b31 b78 b85
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d11190 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 29 ∨ v 69 ∨ v 47 ∨ ¬ v 71 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b61 : v 61 := u5x3 h.g24.c4132 (neg2 b71) b43 b47 b68
  exact u4x4 h.g29.c4890 (neg2 b61) b29 b83 b43

theorem d11191 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 84 ∨ ¬ v 55 ∨ ¬ v 83 ∨ v 54 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 71 ∨ v 40 ∨ v 34 ∨ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b75 : v 75 := u5x2 h.g47.c8302 (neg2 b55) b42 (neg2 b84) b89
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b15 : v 15 := u5x1 h.g10.c1825 (neg2 b71) b54 b20 b68
  have b22 : v 22 := u5x1 h.g12.c2473 (neg2 b71) b54 b27 b68
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b19) (neg2 b26)

theorem d11192 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 69 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 71 ∨ v 43 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u7x0 (d11190 v h) b29 b69 b47 (neg2 b71) b43 b34
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b57 : ¬ v 57 := u5x3 h.g4.c528 (neg2 b71) b1 b54 b7
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b84 : v 84 := u5x3 h.g30.c4971 (neg2 b64) b1 b29 b43
  have b63 : v 63 := u13x0 (d11191 v h) (neg2 b84) (neg2 b55) (neg2 b83) b54 b47 (neg2 b6) (neg2 b71) b40 b34 b42 (neg2 b5) b70
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b68 : v 68 := u5x4 h.g24.c4117 (neg2 b71) b43 b54 (neg2 b63)
  have b91 : ¬ v 91 := u4x3 h.g47.c8306 (neg2 b55) b42 b75
  exact u5x5 h.g45.c7987 (neg2 b68) b34 (neg2 b76) (neg2 b83) b91

theorem d11193 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 29 ∨ ¬ v 41 ∨ v 78 ∨ ¬ v 36 ∨ ¬ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : v 32 := u6x1 (d10555 v h) (neg2 b39) b78 (neg2 b41) (neg2 b6) (neg2 b48)
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d11194 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 82 ∨ v 69 ∨ ¬ v 71 ∨ v 43 ∨ v 40 ∨ v 34 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b63 : ¬ v 63 := u4x0 h.g30.c4935 b43 (neg2 b71) b83
  exact u4x4 h.g22.c3945 (neg2 b89) b40 b63 b42

theorem d11195 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b6 : v 6 := u6x1 (d11167 v h) b85 b43 b34 b42 b7
  have b36 : v 36 := u4x3 (d10664 v h) (neg2 b71) b43 b42
  have b78 : ¬ v 78 := u3x1 (d10871 v h) (neg2 b71) b43
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b41 : v 41 := u10x0 (d11188 v h) b47 b78 (neg2 b36) b85 b40 b34 b42 b7 b70
  have b29 : v 29 := u12x0 (d11192 v h) b69 b47 (neg2 b6) (neg2 b71) b43 b40 b34 b42 b7 (neg2 b5) b70
  have b39 : ¬ v 39 := u7x0 (d11193 v h) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g20.c3624 b39 b40 b42
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b54 : ¬ v 54 := u8x0 (d11194 v h) b82 b69 (neg2 b71) b43 b40 b34 b42
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b57 : ¬ v 57 := u5x3 h.g4.c528 (neg2 b71) b1 b54 b7
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b32 : v 32 := u4x1 h.g37.c6838 (neg2 b61) b39 b90
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  exact u5x5 h.g37.c6903 (neg2 b64) b4 b77 b39 b46

theorem d11196 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 6 ∨ ¬ v 85 ∨ v 43 ∨ v 40 ∨ v 34 ∨ ¬ v 35 ∨ v 7 ∨ ¬ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b33 : v 33 := u6x3 (d9574 v h) b34 b70 b78 b29 b6
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b69 : ¬ v 69 := u5x0 h.g41.c7521 b40 b77 (neg2 b82) b47
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  exact u4x4 h.g40.c7335 (neg2 b62) b40 b76 b47

theorem d11197 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 71 ∨ v 90 ∨ v 47 ∨ v 6 ∨ v 43 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b57 : ¬ v 57 := u5x0 h.g48.c8368 b7 (neg2 b77) b42 b90
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b84 : v 84 := u5x3 h.g44.c7885 (neg2 b64) b6 b34 b91
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b89 : v 89 := u5x4 h.g47.c8311 (neg2 b55) b42 (neg2 b77) (neg2 b84)
  have b63 : ¬ v 63 := u4x0 h.g30.c4935 b43 (neg2 b71) b83
  exact u4x4 h.g22.c3945 (neg2 b89) b40 b63 b42

theorem d11198 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 54 ∨ v 47 ∨ v 6 ∨ ¬ v 85 ∨ v 43 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b82 : v 82 := u5x3 h.g28.c4745 (neg2 b56) b43 (neg2 b71) (neg2 b85)
  have b77 : ¬ v 77 := u10x0 (d11197 v h) (neg2 b71) b90 b47 b6 b43 b40 b34 b42 b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b57 : ¬ v 57 := u5x0 h.g29.c4773 b1 (neg2 b71) b83 b43
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b84 : v 84 := u5x3 h.g44.c7876 (neg2 b64) b6 (neg2 b76) b91
  exact u4x4 h.g7.c882 (neg2 b84) b7 b55 b6

theorem d11199 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 71 ∨ v 90 ∨ v 47 ∨ ¬ v 29 ∨ v 6 ∨ v 43 ∨ v 40 ∨ v 34 ∨ ¬ v 35 ∨ v 42 ∨ v 7 ∨ ¬ v 49 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b57 : ¬ v 57 := u5x0 h.g48.c8368 b7 (neg2 b77) b42 b90
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b36 : v 36 := u4x0 h.g19.c3540 b40 b57 b42
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b83 : ¬ v 83 := u5x3 h.g44.c7888 (neg2 b64) b6 b34 b91
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d11200 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 47 ∨ v 6 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b29 : v 29 := u10x0 (d11196 v h) b6 (neg2 b85) b43 b40 b34 (neg2 b35) b7 (neg2 b49) b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b41 : v 41 := u7x0 (d11169 v h) b6 b43 b34 b42 b7 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b71 : ¬ v 71 := u11x0 (d11198 v h) (neg2 b54) b47 b6 (neg2 b85) b43 b40 b34 b42 b7 b70
  have b77 : ¬ v 77 := u14x0 (d11199 v h) b71 b90 b47 (neg2 b29) b6 b43 b40 b34 (neg2 b35) b42 b7 (neg2 b49) (neg2 b5)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b38 : v 38 := u4x0 h.g20.c3597 b40 (neg2 b62) b42
  have b39 : v 39 := u4x0 h.g20.c3624 b40 (neg2 b62) b42
  have b78 : ¬ v 78 := u5x3 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b85)
  have b45 : ¬ v 45 := u4x1 h.g4.c434 (neg2 b38) (neg2 b41) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  have b3 : v 3 := u4x0 h.g33.c5790 b71 b78 b45
  have b4 : v 4 := u4x0 h.g34.c6438 b71 b78 b46
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d11201 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 6 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b29 : v 29 := u10x0 (d11196 v h) b6 (neg2 b85) b43 b40 b34 (neg2 b35) b7 (neg2 b49) b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b54 : ¬ v 54 := u6x0 (d11200 v h) b47 b6 b42 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b90 : ¬ v 90 := u9x0 (d11137 v h) (neg2 b56) b6 b40 b34 b43 b91 b42 b70
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b33 : v 33 := u5x2 (d10938 v h) b40 b90 (neg2 b75) b42
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b21 : ¬ v 21 := u4x2 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  exact u4x4 h.g10.c1740 b15 b50 b57 b21

theorem d11202 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b47 : v 47 := u5x0 (d11201 v h) b6 b42 b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  exact u9x9 (d9931 v h) b33 b42 (neg2 b82) b7 b40 b62 b43 b6 b70

theorem d11203 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 29 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 43 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b69 : v 69 := u12x1 (d11192 v h) b29 b47 (neg2 b6) (neg2 b71) b43 b40 b34 b42 b7 (neg2 b5) b70
  have b57 : ¬ v 57 := u5x3 h.g4.c528 (neg2 b71) b1 b54 b7
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b63 : ¬ v 63 := u5x3 h.g24.c4135 (neg2 b71) b43 b47 b68
  exact u13x13 (d11191 v h) b63 (neg2 b84) (neg2 b55) (neg2 b83) b54 b47 (neg2 b6) (neg2 b71) b40 b34 b42 (neg2 b5) b70

theorem d11204 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 29 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b71 : ¬ v 71 := u12x0 (d11203 v h) b29 b47 (neg2 b6) (neg2 b85) b43 b40 b34 b42 b7 (neg2 b5) b70
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b84 : v 84 := u5x3 h.g30.c4970 (neg2 b64) b1 b29 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b21 : v 21 := u8x0 (d11148 v h) (neg2 b82) b62 (neg2 b77) b68 b54 (neg2 b6) (neg2 b5)
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x0 h.g2.c272 (neg2 b33) (neg2 b21) (neg2 b35)
  exact u4x4 h.g12.c2329 (neg2 b89) b19 b20 b70

theorem d11205 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b36 : v 36 := u5x0 (d9700 v h) (neg2 b85) b29 b43 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b77 : ¬ v 77 := u5x0 (d11204 v h) b29 b42 b70 (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b41 : v 41 := u4x1 h.g21.c3789 (neg2 b76) b40 b42
  have b26 : ¬ v 26 := u5x1 (d9154 v h) b68 (neg2 b76) (neg2 b5) b54
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d11207 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 56 ∨ ¬ v 77 ∨ v 90 ∨ ¬ v 29 ∨ ¬ v 85 ∨ ¬ v 35 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b28 : v 28 := u5x1 h.g48.c8449 (neg2 b60) (neg2 b77) b42 b90
  have b22 : v 22 := u5x1 h.g14.c2848 (neg2 b85) b56 (neg2 b60) b70
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d11209 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 75 ∨ ¬ v 36 ∨ ¬ v 61 ∨ ¬ v 41 ∨ v 90 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 43 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : ¬ v 78 := u5x3 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b85)
  have b39 : ¬ v 39 := u7x0 (d11193 v h) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)
  have b32 : v 32 := u4x1 h.g37.c6838 (neg2 b61) b39 b90
  have b46 : v 46 := u4x1 h.g36.c6687 (neg2 b56) b75 b39
  exact u4x4 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35) (neg2 b49)

theorem d11210 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 77 ∨ ¬ v 54 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b57 : ¬ v 57 := u5x0 h.g48.c8368 b7 (neg2 b77) b42 b90
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b36 : v 36 := u4x0 h.g19.c3540 b40 b57 b42
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b41 : v 41 := u4x3 h.g21.c3816 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b60 : ¬ v 60 := u9x0 (d11207 v h) b56 (neg2 b77) b90 (neg2 b29) (neg2 b85) (neg2 b35) b42 b70
  have b39 : v 39 := u4x0 h.g20.c3621 b40 b60 b42
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b81 : ¬ v 81 := u5x3 h.g37.c6916 (neg2 b64) b4 b32 b91
  have b68 : ¬ v 68 := u4x3 h.g16.c3131 b32 (neg2 b54) b34
  have b74 : v 74 := u7x0 (d9501 v h) b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)
  exact u5x5 h.g24.c4216 (neg2 b74) b46 b47 (neg2 b63) b68

theorem d11211 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 54 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b41 : v 41 := u4x3 h.g21.c3816 (neg2 b77) b42 b40
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b57 : ¬ v 57 := u5x0 h.g48.c8368 b7 (neg2 b77) b42 b90
  have b36 : v 36 := u4x0 h.g19.c3540 b40 b57 b42
  have b56 : v 56 := u6x0 (d11210 v h) (neg2 b77) (neg2 b54) b42 b70 (neg2 b48)
  have b75 : v 75 := u13x1 (d11209 v h) (neg2 b56) (neg2 b36) (neg2 b61) (neg2 b41) b90 (neg2 b29) (neg2 b6) (neg2 b85) b43 (neg2 b35) (neg2 b49) (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7533 b40 (neg2 b75) b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7371 b47 (neg2 b75) b40
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  exact u4x4 h.g43.c7804 (neg2 b54) b34 b82 b89

theorem d11212 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 54 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  exact u5x5 h.g43.c7792 (neg2 b54) b34 b75 b41 b89

theorem d11213 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 36 ∨ ¬ v 54 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b41 : v 41 := u6x0 (d11212 v h) (neg2 b54) b40 b34 b42 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b77 : ¬ v 77 := u5x0 (d11211 v h) (neg2 b54) b42 b70 (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b39 : v 39 := u4x0 h.g20.c3624 b40 (neg2 b62) b42
  have b78 : ¬ v 78 := u5x3 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b85)
  exact u7x7 (d11193 v h) (neg2 b39) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)

theorem d11214 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 54 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b41 : v 41 := u6x0 (d11212 v h) (neg2 b54) b40 b34 b42 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b77 : ¬ v 77 := u5x0 (d11211 v h) (neg2 b54) b42 b70 (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b56 : ¬ v 56 := u6x0 (d11213 v h) (neg2 b36) (neg2 b54) b42 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b33 : v 33 := u5x2 h.g40.c7378 (neg2 b63) b47 b40 b90
  have b78 : ¬ v 78 := u5x0 h.g25.c4324 b43 b47 (neg2 b63) b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4432 b47 (neg2 b63) b69
  have b39 : ¬ v 39 := u7x0 (d11193 v h) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b26 : v 26 := u4x1 h.g14.c2974 (neg2 b89) (neg2 b60) b70
  have b22 : v 22 := u5x1 h.g14.c2848 (neg2 b85) b56 (neg2 b60) b70
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d11215 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b77 : ¬ v 77 := u5x0 (d11211 v h) (neg2 b54) b42 b70 (neg2 b48)
  have b36 : ¬ v 36 := u5x0 (d11214 v h) (neg2 b54) b42 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  exact u4x4 h.g23.c4018 b43 (neg2 b56) (neg2 b63) b64

theorem d11216 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 56 ∨ ¬ v 36 ∨ ¬ v 41 ∨ v 91 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 43 ∨ v 40 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b78 : ¬ v 78 := u5x3 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b85)
  have b39 : ¬ v 39 := u7x0 (d11193 v h) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)
  have b32 : v 32 := u4x2 h.g38.c7054 (neg2 b69) b39 b91
  have b46 : v 46 := u4x1 h.g36.c6687 (neg2 b56) b75 b39
  exact u4x4 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35) (neg2 b49)

theorem d11217 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 77 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x0 (d11215 v h) b42 b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b36 : v 36 := u4x0 h.g19.c3540 b40 b57 b42
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b41 : v 41 := u4x3 h.g21.c3816 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b69 : ¬ v 69 := u14x0 (d11216 v h) (neg2 b56) (neg2 b36) (neg2 b41) b91 (neg2 b29) b47 (neg2 b6) (neg2 b85) b43 b40 (neg2 b35) (neg2 b49) (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  exact u10x10 (d11147 v h) (neg2 b75) (neg2 b77) b50 b54 (neg2 b29) (neg2 b33) b47 (neg2 b6) b40 (neg2 b5)

theorem d11218 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u4x0 (d11215 v h) b42 b70 (neg2 b48)
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b41 : v 41 := u4x3 h.g21.c3816 (neg2 b77) b42 b40
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b36 : v 36 := u4x0 h.g19.c3540 b40 b57 b42
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b56 : ¬ v 56 := u5x0 (d11217 v h) (neg2 b77) b42 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b60 : ¬ v 60 := u9x0 (d11207 v h) b56 (neg2 b77) b90 (neg2 b29) (neg2 b85) (neg2 b35) b42 b70
  have b39 : v 39 := u4x0 h.g20.c3621 b40 b60 b42
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b81 : ¬ v 81 := u5x3 h.g37.c6916 (neg2 b64) b4 b32 b91
  have b83 : v 83 := u5x3 h.g37.c6886 (neg2 b63) b46 b32 b90
  have b74 : v 74 := u7x0 (d9501 v h) b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  exact u5x5 h.g24.c4216 (neg2 b74) b46 b47 (neg2 b63) b68

theorem d11219 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 69 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 85 ∨ v 43 ∨ v 40 ∨ v 34 ∨ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : v 36 := u4x0 h.g19.c3546 b40 b41 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4003 b42 b40 b41 b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b63 : ¬ v 63 := u9x5 (d10585 v h) b41 b91 b34 b43 b42 (neg2 b36) (neg2 b29) b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  exact u5x5 h.g28.c4736 (neg2 b56) b43 b75 b82 (neg2 b85)

theorem d11220 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 33 ∨ v 50 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 35 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b21 : ¬ v 21 := u4x2 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11221 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 63 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 85 ∨ v 34 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b19 : ¬ v 19 := u7x0 (d11220 v h) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)
  have b20 : v 20 := u5x1 h.g12.c2350 (neg2 b90) b19 b63 b70
  have b15 : v 15 := u5x1 h.g11.c2215 (neg2 b85) b19 b63 b70
  exact u4x4 h.g2.c278 (neg2 b15) (neg2 b36) (neg2 b20) (neg2 b41)

theorem d11222 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 90 ∨ v 50 ∨ ¬ v 29 ∨ v 47 ∨ ¬ v 6 ∨ v 40 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : v 33 := u5x2 (d10938 v h) b40 b90 (neg2 b75) b42
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  exact u7x7 (d11220 v h) (neg2 b19) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)

theorem d11223 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 36 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x0 (d11218 v h) b42 b70 (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b41 : v 41 := u10x0 (d11219 v h) b69 (neg2 b29) b47 (neg2 b85) b43 b40 b34 b42 b70
  have b63 : ¬ v 63 := u7x0 (d11052 v h) b69 b43 b40 (neg2 b56) (neg2 b85) b47
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b90 : ¬ v 90 := u11x0 (d11221 v h) b63 (neg2 b36) (neg2 b41) (neg2 b29) (neg2 b6) (neg2 b85) b34 (neg2 b35) (neg2 b5) b70
  have b75 : ¬ v 75 := u10x0 (d11222 v h) b90 b50 (neg2 b29) b47 (neg2 b6) b40 (neg2 b35) b42 (neg2 b5)
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b78 : ¬ v 78 := u5x3 h.g28.c4739 (neg2 b56) b43 b75 (neg2 b85)
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b39 : ¬ v 39 := u7x0 (d11193 v h) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)
  exact u4x4 h.g20.c3624 b39 b40 (neg2 b62) b42

theorem d11224 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11152 v h) b42 b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b6 : v 6 := u4x0 (d11202 v h) b42 b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u4x0 (d11205 v h) b42 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x0 (d11218 v h) b42 b70 (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b41 : v 41 := u10x0 (d11219 v h) b69 (neg2 b29) b47 (neg2 b85) b43 b40 b34 b42 b70
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b56 : ¬ v 56 := u5x0 (d11223 v h) (neg2 b36) b42 b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b33 : v 33 := u5x2 h.g40.c7378 (neg2 b63) b47 b40 b90
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b78 : ¬ v 78 := u5x0 h.g25.c4324 b43 b47 (neg2 b63) b69
  have b84 : v 84 := u5x3 h.g30.c4952 (neg2 b64) b1 b77 (neg2 b85)
  have b39 : ¬ v 39 := u7x0 (d11193 v h) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b6) (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g20.c3624 b39 b40 b42
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b22 : v 22 := u5x1 h.g14.c2848 (neg2 b85) b56 (neg2 b60) b70
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b26 : v 26 := u6x1 (d9654 v h) (neg2 b89) (neg2 b22) b70 b40 (neg2 b36)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d11225 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d11184 v h) b42 b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11187 v h) b42 b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11195 v h) b42 b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x0 (d11218 v h) b42 b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 (d11224 v h) b42 b70 (neg2 b48)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  exact u4x4 h.g23.c4018 b43 (neg2 b56) (neg2 b63) b64

theorem d11226 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 85 ∨ ¬ v 43 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b57 : ¬ v 57 := u6x0 (d10721 v h) (neg2 b78) b7 b29 b41 b70
  have b33 : v 33 := u4x1 h.g15.c3054 b29 b57 b35
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  exact u5x5 h.g6.c729 (neg2 b78) b1 (neg2 b50) b6 b7

theorem d11227 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ v 34 ∨ v 85 ∨ v 36 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b55 : v 55 := u5x2 h.g16.c3150 (neg2 b78) b29 b34 b35
  have b62 : v 62 := u5x3 h.g6.c723 (neg2 b78) b1 (neg2 b50) b7
  have b90 : ¬ v 90 := u4x0 h.g22.c3967 b41 (neg2 b55) b70
  exact u4x4 h.g30.c4921 (neg2 b62) b36 b29 b90

theorem d11228 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 34 ∨ v 85 ∨ v 36 ∨ ¬ v 40 ∨ v 41 ∨ ¬ v 42 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u8x0 (d11227 v h) b29 b34 b85 b36 b41 b7 b70
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b62 : ¬ v 62 := u4x0 h.g30.c4921 b36 b29 b90
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  have b78 : ¬ v 78 := u5x0 h.g6.c714 b1 b55 b62 b7
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d11229 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 6 ∨ v 34 ∨ ¬ v 43 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b57 : ¬ v 57 := u5x3 h.g6.c717 (neg2 b78) b1 b55 b7
  exact u4x4 h.g12.c2406 b22 b26 b57 b28

theorem d11230 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ v 90 ∨ v 35 ∨ ¬ v 29 ∨ v 34 ∨ ¬ v 43 ∨ v 47 ∨ ¬ v 40 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b91 : ¬ v 91 := u4x0 h.g19.c3510 b35 (neg2 b54) b34
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b39 : v 39 := u4x3 h.g36.c6687 (neg2 b56) b46 b75
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33) (neg2 b40)

theorem d11231 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 69 ∨ ¬ v 33 ∨ v 54 ∨ ¬ v 56 ∨ v 90 ∨ v 35 ∨ v 45 ∨ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b76 : ¬ v 76 := u10x1 (d10625 v h) b54 b45 (neg2 b63) b47 b35 b41 (neg2 b49) b34 (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g26.c4432 b47 (neg2 b63) b69
  have b38 : v 38 := u5x3 h.g34.c6226 (neg2 b63) b45 b76 b90
  have b31 : v 31 := u4x2 h.g33.c6051 (neg2 b56) b45 b82
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33) (neg2 b40)

theorem d11232 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 54 ∨ ¬ v 56 ∨ v 90 ∨ v 35 ∨ v 45 ∨ ¬ v 6 ∨ v 34 ∨ v 36 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b33 : v 33 := u5x2 h.g17.c3300 (neg2 b83) b34 (neg2 b61) b35
  have b55 : v 55 := u5x2 h.g17.c3282 (neg2 b83) b34 (neg2 b61) b35
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b69 : ¬ v 69 := u4x3 h.g19.c3536 b36 (neg2 b55) b41
  have b63 : ¬ v 63 := u12x0 (d11231 v h) b69 (neg2 b33) b54 (neg2 b56) b90 b35 b45 b34 (neg2 b40) b70 (neg2 b48)
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d11233 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 54 ∨ v 90 ∨ ¬ v 78 ∨ v 36 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b62 : v 62 := u5x3 h.g6.c723 (neg2 b78) b1 (neg2 b50) b7
  exact u4x4 h.g29.c4903 (neg2 b62) b36 b76 b90

theorem d11234 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 69 ∨ v 54 ∨ ¬ v 56 ∨ v 90 ∨ v 35 ∨ v 45 ∨ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b76 : ¬ v 76 := u10x1 (d10625 v h) b54 b45 (neg2 b63) b47 b35 b41 (neg2 b49) b34 (neg2 b48)
  have b33 : ¬ v 33 := u12x2 (d11231 v h) (neg2 b63) b69 b54 (neg2 b56) b90 b35 b45 b34 (neg2 b40) b70 (neg2 b48)
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  exact u4x4 h.g17.c3303 (neg2 b83) b34 b33 b35

theorem d11235 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 69 ∨ ¬ v 56 ∨ v 84 ∨ v 35 ∨ v 45 ∨ v 34 ∨ v 47 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : v 75 := u4x2 h.g33.c6033 (neg2 b56) b45 b82
  exact u4x4 h.g24.c4240 (neg2 b75) b47 b61 b68

theorem d11236 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 33 ∨ v 63 ∨ v 77 ∨ v 54 ∨ v 84 ∨ v 45 ∨ v 34 ∨ v 36 ∨ ¬ v 40 ∨ v 41 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b91 : v 91 := u5x4 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b41
  have b31 : v 31 := u4x1 h.g34.c6375 (neg2 b68) b84 b45
  have b50 : ¬ v 50 := u5x2 h.g8.c1072 (neg2 b91) b7 b63 b70
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  exact u5x5 h.g34.c6255 (neg2 b64) b3 b77 b38 b45

theorem d11237 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u5x0 (d11226 v h) b85 (neg2 b43) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b29 : v 29 := u9x0 (d11228 v h) b34 b85 b36 (neg2 b40) b41 (neg2 b42) b7 b70
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b90 : ¬ v 90 := u7x0 (d11229 v h) (neg2 b78) (neg2 b6) b34 (neg2 b43) b70 (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b45 : ¬ v 45 := u7x0 (d10624 v h) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b54 : ¬ v 54 := u11x0 (d11230 v h) (neg2 b56) b90 b35 (neg2 b29) b34 (neg2 b43) b47 (neg2 b40) b41 b70
  have b77 : ¬ v 77 := u12x0 (d11232 v h) b54 (neg2 b56) b90 b35 b45 (neg2 b6) b34 b36 (neg2 b40) b70 (neg2 b48)
  have b69 : ¬ v 69 := u7x0 (d11233 v h) b54 b90 (neg2 b78) b36 b41 b7
  have b63 : ¬ v 63 := u11x0 (d11234 v h) b69 b54 (neg2 b56) b90 b35 b45 b34 (neg2 b40) b70 (neg2 b48)
  have b33 : v 33 := u9x0 (d11235 v h) b69 (neg2 b56) b84 b35 b45 b34 b47 b70
  have b76 : ¬ v 76 := u14x0 (d11236 v h) (neg2 b33) b63 b77 b54 b84 b45 b34 b36 (neg2 b40) b41 b7 (neg2 b5) b70
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b55 : v 55 := u5x2 h.g6.c714 (neg2 b78) b1 b62 b7
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b31 : v 31 := u4x2 h.g33.c6051 (neg2 b56) b45 b82
  have b3 : v 3 := u5x1 h.g34.c6249 (neg2 b64) b77 b84 b45
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d11238 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 68 ∨ v 90 ∨ v 35 ∨ v 45 ∨ ¬ v 29 ∨ v 34 ∨ ¬ v 43 ∨ v 47 ∨ ¬ v 40 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b30 : v 30 := u4x0 h.g15.c3078 (neg2 b54) b34 b35
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b72 : ¬ v 72 := u5x0 h.g24.c4159 b44 b47 b61 b68
  have b39 : ¬ v 39 := u4x1 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b40)
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  have b11 : v 11 := u4x0 h.g35.c6471 b72 b39 b46
  have b10 : v 10 := u4x0 h.g33.c5823 b72 b38 b45
  exact u4x4 h.g1.c180 (neg2 b10) (neg2 b31) (neg2 b11) (neg2 b32)

theorem d11239 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 43 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11226 v h) b85 (neg2 b43) b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b29 : v 29 := u9x0 (d11228 v h) b34 b85 b36 (neg2 b40) b41 (neg2 b42) b7 b70
  have b45 : ¬ v 45 := u7x0 (d10624 v h) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b90 : ¬ v 90 := u7x0 (d11229 v h) (neg2 b78) (neg2 b6) b34 (neg2 b43) b70 (neg2 b48)
  have b56 : ¬ v 56 := u6x0 (d11237 v h) b85 (neg2 b43) (neg2 b40) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b54 : ¬ v 54 := u12x0 (d11238 v h) b68 b90 b35 b45 (neg2 b29) b34 (neg2 b43) b47 (neg2 b40) b41 b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b55 : v 55 := u5x2 h.g6.c714 (neg2 b78) b1 b62 b7
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b26 : v 26 := u8x0 (d11069 v h) b69 (neg2 b89) b62 (neg2 b78) (neg2 b43) b70 (neg2 b48)
  have b77 : v 77 := u5x2 h.g30.c4957 (neg2 b64) b1 b36 b91
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d11240 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ v 34 ∨ ¬ v 85 ∨ v 36 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b78 : ¬ v 78 := u5x0 h.g6.c720 b1 b55 b6 b7
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  exact u5x5 h.g44.c7891 (neg2 b64) b6 b34 b41 b91

theorem d11241 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 85 ∨ ¬ v 43 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b6 : v 6 := u8x0 (d11240 v h) b35 b34 (neg2 b85) b36 b41 b7 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  have b76 : v 76 := u9x1 (d11164 v h) (neg2 b90) (neg2 b85) b41 (neg2 b6) (neg2 b43) b34 b70 (neg2 b48)
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d11242 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u5x0 (d11239 v h) (neg2 b43) (neg2 b40) b70 (neg2 b48)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b90 : ¬ v 90 := u5x0 (d11241 v h) (neg2 b85) (neg2 b43) b70 (neg2 b48)
  have b54 : ¬ v 54 := u11x0 (d11230 v h) (neg2 b56) b90 b35 (neg2 b29) b34 (neg2 b43) b47 (neg2 b40) b41 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  exact u4x4 h.g40.c7365 (neg2 b63) b47 (neg2 b75) b83

theorem d11243 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 33 ∨ v 35 ∨ ¬ v 34 ∨ v 85 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b75 : v 75 := u4x2 h.g28.c4740 (neg2 b56) b43 (neg2 b78)
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b57 : ¬ v 57 := u5x3 h.g6.c717 (neg2 b78) b1 b55 b7
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b82 : ¬ v 82 := u4x2 h.g40.c7323 (neg2 b61) b33 b47
  have b32 : v 32 := u4x0 h.g16.c3138 b33 (neg2 b61) b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3460 b33 (neg2 b61) b70
  have b77 : v 77 := u5x2 h.g30.c4956 (neg2 b64) b1 (neg2 b78) b43
  have b36 : ¬ v 36 := u7x5 (d10518 v h) (neg2 b32) b71 (neg2 b34) (neg2 b6) b85 (neg2 b29)
  have b54 : ¬ v 54 := u5x0 h.g47.c8281 b35 (neg2 b77) b82 b89
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d11244 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 69 ∨ ¬ v 54 ∨ v 33 ∨ ¬ v 78 ∨ v 35 ∨ v 43 ∨ v 47 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b76 : v 76 := u4x2 h.g30.c4929 (neg2 b63) b43 (neg2 b78)
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b91 : v 91 := u4x3 h.g45.c8017 (neg2 b69) b41 (neg2 b76)
  exact u4x4 h.g47.c8291 (neg2 b54) b35 b82 (neg2 b91)

theorem d11245 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 54 ∨ v 56 ∨ v 32 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 78 ∨ v 35 ∨ v 43 ∨ v 47 ∨ v 41 ∨ ¬ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  have b63 : ¬ v 63 := u9x0 (d11244 v h) (neg2 b69) (neg2 b54) b33 (neg2 b78) b35 b43 b47 b41
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b91 : ¬ v 91 := u5x0 h.g18.c3493 b35 b56 b63 b70
  have b88 : ¬ v 88 := u5x0 h.g18.c3430 b32 b33 b63 b70
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b76 : ¬ v 76 := u4x2 h.g45.c8017 (neg2 b69) b41 b91
  have b28 : v 28 := u4x0 h.g46.c8155 b35 b81 b88
  have b22 : v 22 := u5x1 h.g29.c4848 (neg2 b60) b76 (neg2 b78) b43
  exact u4x4 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28) (neg2 b42)

theorem d11246 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 75 ∨ v 32 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 78 ∨ v 35 ∨ v 43 ∨ v 47 ∨ v 41 ∨ ¬ v 42 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b56 : ¬ v 56 := u4x0 h.g28.c4740 b43 b75 (neg2 b78)
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  have b69 : ¬ v 69 := u13x0 (d11245 v h) (neg2 b54) b56 b32 (neg2 b36) b33 (neg2 b78) b35 b43 b47 b41 (neg2 b42) b70
  have b63 : ¬ v 63 := u5x3 h.g25.c4324 (neg2 b78) b43 b47 b69
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b88 : ¬ v 88 := u5x0 h.g18.c3430 b32 b33 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b28 : v 28 := u4x0 h.g46.c8155 b35 b81 b88
  have b22 : v 22 := u5x1 h.g13.c2659 (neg2 b78) b55 (neg2 b60) b69
  exact u4x4 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28) (neg2 b42)

theorem d11247 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 90 ∨ ¬ v 6 ∨ ¬ v 78 ∨ v 84 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b54 : ¬ v 54 := u12x0 (d11246 v h) b75 b32 (neg2 b36) b33 (neg2 b78) b35 b43 b47 b41 (neg2 b42) b70
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b57 : ¬ v 57 := u5x0 h.g29.c4765 b1 b76 (neg2 b78) b90
  have b64 : ¬ v 64 := u5x0 h.g30.c4953 b1 b77 b84 b43
  exact u4x4 h.g23.c4024 b43 b47 b57 b64

theorem d11248 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 54 ∨ v 90 ∨ v 33 ∨ v 35 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  have b89 : ¬ v 89 := u4x0 h.g18.c3460 b33 (neg2 b61) b70
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d11249 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 36 ∨ v 90 ∨ v 68 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 78 ∨ v 35 ∨ v 43 ∨ v 47 ∨ v 41 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u6x0 (d11248 v h) (neg2 b54) b90 b33 b35 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b50 : ¬ v 50 := u5x0 h.g27.c4581 b1 b75 b36 b43
  have b56 : ¬ v 56 := u4x0 h.g28.c4743 b43 b75 b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b63 : ¬ v 63 := u5x3 h.g25.c4324 (neg2 b78) b43 b47 b69
  have b89 : ¬ v 89 := u5x0 h.g18.c3439 b33 b56 b63 b70
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b12 : v 12 := u4x0 h.g38.c7134 b33 (neg2 b82) b47
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b22 : v 22 := u5x1 h.g13.c2662 (neg2 b78) b55 b27 b69
  have b8 : v 8 := u5x1 h.g9.c1366 (neg2 b78) b55 b13 b69
  exact u4x4 h.g1.c151 (neg2 b8) (neg2 b22) (neg2 b12) (neg2 b26)

theorem d11250 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 85 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b90 : ¬ v 90 := u10x0 (d11243 v h) b33 b35 (neg2 b34) b85 b43 b47 b41 b7 b70
  have b36 : ¬ v 36 := u9x0 (d11247 v h) b90 (neg2 b6) (neg2 b78) b84 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b54 : ¬ v 54 := u13x0 (d11249 v h) b36 b90 b68 b33 (neg2 b6) (neg2 b78) b35 b43 b47 b41 (neg2 b5) b70
  have b69 : ¬ v 69 := u7x0 (d11233 v h) b54 b90 (neg2 b78) b36 b41 b7
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b62 : v 62 := u5x3 h.g25.c4321 (neg2 b78) b43 b47 b69
  exact u4x4 h.g29.c4905 (neg2 b62) b36 b76 b43

theorem d11251 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 71 ∨ v 35 ∨ v 34 ∨ v 85 ∨ ¬ v 40 ∨ v 41 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u4x1 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b40)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d11252 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 78 ∨ v 84 ∨ v 35 ∨ v 34 ∨ ¬ v 40 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b83 : ¬ v 83 := u7x1 (d10573 v h) b34 b35 b41 (neg2 b36) (neg2 b29) b70
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b55 : ¬ v 55 := u6x1 (d10540 v h) b41 b34 (neg2 b36) (neg2 b29) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b76 : ¬ v 76 := u7x6 (d9497 v h) b33 b41 b83 b84 b34 b35
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  exact u4x4 h.g37.c6847 (neg2 b62) b39 b76 b90

theorem d11253 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 36 ∨ v 54 ∨ ¬ v 78 ∨ v 34 ∨ v 43 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  exact u4x4 h.g29.c4905 (neg2 b62) b36 b76 b43

theorem d11254 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 85 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b34 : ¬ v 34 := u5x0 (d11250 v h) b85 (neg2 b40) b70 (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b29 : v 29 := u4x3 (d10388 v h) (neg2 b78) b35 b43
  have b54 : ¬ v 54 := u9x0 (d11251 v h) b71 b35 b34 b85 (neg2 b40) b41 (neg2 b5) b70
  have b36 : ¬ v 36 := u10x0 (d11252 v h) (neg2 b29) (neg2 b78) b84 b35 b34 (neg2 b40) b41 b7 b70
  have b90 : ¬ v 90 := u9x0 (d11253 v h) b36 b54 (neg2 b78) b34 b43 b41 b7 b70
  have b69 : ¬ v 69 := u7x0 (d11233 v h) b54 b90 (neg2 b78) b36 b41 b7
  have b62 : v 62 := u5x3 h.g25.c4321 (neg2 b78) b43 b47 b69
  have b63 : ¬ v 63 := u5x3 h.g25.c4324 (neg2 b78) b43 b47 b69
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b91 : v 91 := u5x4 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b41
  have b56 : v 56 := u5x2 h.g19.c3499 (neg2 b91) b35 b34 b70
  have b50 : ¬ v 50 := u5x2 h.g8.c1072 (neg2 b91) b7 b63 b70
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b77 : v 77 := u5x2 h.g30.c4956 (neg2 b64) b1 (neg2 b78) b43
  have b45 : v 45 := u12x5 (d11232 v h) (neg2 b77) b54 (neg2 b56) b90 b35 (neg2 b6) b34 b36 (neg2 b40) b70 (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d11255 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 33 ∨ v 90 ∨ v 34 ∨ v 85 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b69 : v 69 := u5x2 (d10977 v h) b34 (neg2 b61) b33 b70
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  have b68 : ¬ v 68 := u5x4 h.g17.c3299 (neg2 b83) b34 b33 (neg2 b61)
  have b91 : v 91 := u5x4 h.g45.c8005 (neg2 b69) b41 b77 (neg2 b83)
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b63 : ¬ v 63 := u5x3 h.g24.c4117 (neg2 b71) b43 b54 b68
  exact u4x4 h.g8.c1065 (neg2 b91) b7 b56 b63

theorem d11256 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b34 : ¬ v 34 := u5x0 (d11250 v h) b85 (neg2 b40) b70 (neg2 b48)
  have b35 : v 35 := u5x0 (d11254 v h) b85 (neg2 b40) b70 (neg2 b48)
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b78 : v 78 := u10x0 (d11255 v h) b33 b90 b34 b85 b43 b47 b41 b7 b70
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d11257 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 54 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b33 : v 33 := u8x1 (d11116 v h) b29 b47 b43 (neg2 b85) b35 b7 b70
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b64 : v 64 := u4x3 h.g23.c4018 b43 (neg2 b56) (neg2 b63)
  exact u5x5 h.g6.c851 (neg2 b83) b6 b55 (neg2 b57) (neg2 b64)

theorem d11258 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 33 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 90 ∨ v 35 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : v 71 := u4x1 h.g42.c7577 b6 b41 (neg2 b90)
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b68 : v 68 := u9x1 (d11113 v h) (neg2 b71) b33 (neg2 b56) b6 b43 (neg2 b85) b35 b7
  exact u4x4 h.g41.c7509 (neg2 b68) b33 b84 b47

theorem d11259 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 56 ∨ v 91 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b71 : ¬ v 71 := u5x2 h.g28.c4745 (neg2 b56) b43 b82 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b39 : v 39 := u4x2 h.g37.c7027 (neg2 b68) b32 b91
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d11260 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 68 ∨ v 33 ∨ ¬ v 56 ∨ ¬ v 54 ∨ v 35 ∨ ¬ v 85 ∨ v 43 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : v 82 := u5x3 h.g28.c4745 (neg2 b56) b43 (neg2 b71) (neg2 b85)
  have b61 : v 61 := u5x3 h.g24.c4132 (neg2 b71) b43 b47 b68
  exact u5x5 h.g17.c3264 (neg2 b82) b33 (neg2 b54) (neg2 b61) b35

theorem d11261 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 90 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b29 : v 29 := u12x0 (d11257 v h) b55 (neg2 b56) (neg2 b54) b35 (neg2 b34) (neg2 b85) b43 b47 b7 (neg2 b5) b70
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b6 : v 6 := u11x0 (d11258 v h) b33 b55 (neg2 b56) (neg2 b90) b35 (neg2 b85) b43 b47 b41 b7
  have b68 : ¬ v 68 := u10x0 (d11259 v h) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b56) b91 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b71 : ¬ v 71 := u9x0 (d11260 v h) b68 b33 (neg2 b56) (neg2 b54) b35 (neg2 b85) b43 b47
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b63 : ¬ v 63 := u4x0 h.g40.c7377 b47 b33 (neg2 b82)
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b88 : ¬ v 88 := u5x0 h.g18.c3430 b32 b33 b63 b70
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  exact u4x4 h.g46.c8155 b28 b35 b81 b88

theorem d11262 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 33 ∨ v 36 ∨ ¬ v 90 ∨ v 35 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b71 : ¬ v 71 := u4x2 h.g28.c4752 (neg2 b56) b43 b36
  have b6 : v 6 := u4x0 h.g42.c7577 b71 b41 (neg2 b90)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b27 : v 27 := u4x0 h.g43.c7667 (neg2 b76) b41 (neg2 b90)
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  exact u4x4 h.g13.c2649 (neg2 b77) b28 b26 b61

theorem d11263 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b36 : ¬ v 36 := u8x0 (d11261 v h) (neg2 b90) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x2 h.g28.c4752 (neg2 b56) b43 b36
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b6 : v 6 := u4x0 h.g42.c7577 b71 b41 (neg2 b90)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b84 : ¬ v 84 := u8x0 (d11262 v h) b33 b36 (neg2 b90) b35 (neg2 b40) b70 (neg2 b48)
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b82 : ¬ v 82 := u4x2 h.g40.c7323 (neg2 b61) b33 b47
  have b89 : ¬ v 89 := u4x0 h.g18.c3460 b33 (neg2 b61) b70
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d11264 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c279 (neg2 b36) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  exact u5x5 h.g11.c2221 (neg2 b85) b15 b19 b20 b70

theorem d11265 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 61 ∨ v 50 ∨ v 6 ∨ v 21 ∨ ¬ v 36 ∨ v 91 ∨ v 43 ∨ v 47 ∨ ¬ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b77 : ¬ v 77 := u7x1 (d11117 v h) b21 b50 b57 b61 (neg2 b36) (neg2 b40)
  exact u5x5 h.g44.c7873 (neg2 b64) b6 b77 b41 b91

theorem d11266 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 6 ∨ v 21 ∨ ¬ v 36 ∨ v 90 ∨ v 91 ∨ ¬ v 54 ∨ v 35 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ ¬ v 40 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b61 : ¬ v 61 := u6x0 (d11248 v h) (neg2 b54) b90 b33 b35 b70
  have b57 : v 57 := u11x0 (d11265 v h) b61 b50 b6 b21 (neg2 b36) b91 b43 b47 (neg2 b40) b41
  have b83 : v 83 := u5x3 h.g48.c8371 (neg2 b57) b7 b35 b90
  have b84 : ¬ v 84 := u5x3 h.g48.c8374 (neg2 b57) b7 b35 b90
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b89 : v 89 := u5x4 h.g44.c7816 (neg2 b55) b41 b75 (neg2 b83)
  have b63 : ¬ v 63 := u4x0 h.g40.c7377 b47 b33 (neg2 b82)
  exact u6x6 (d10960 v h) (neg2 b89) b41 (neg2 b29) b63 (neg2 b36) b70

theorem d11267 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 21 ∨ ¬ v 36 ∨ v 90 ∨ v 91 ∨ ¬ v 54 ∨ v 35 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ ¬ v 40 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b33 : v 33 := u15x0 (d11266 v h) b6 b21 (neg2 b36) b90 b91 (neg2 b54) b35 (neg2 b85) b43 b47 (neg2 b40) b41 b7 b70
  have b29 : ¬ v 29 := u4x0 h.g3.c382 (neg2 b36) (neg2 b33) (neg2 b40)
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b64 : v 64 := u4x3 h.g23.c4018 b43 (neg2 b56) (neg2 b63)
  have b84 : ¬ v 84 := u5x3 h.g48.c8374 (neg2 b57) b7 b35 b90
  exact u5x5 h.g30.c4969 (neg2 b64) b1 b29 b84 b91

theorem d11268 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 36 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b90 : ¬ v 90 := u7x0 (d11263 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b21 : ¬ v 21 := u5x0 (d11264 v h) (neg2 b36) (neg2 b40) b70 (neg2 b48)
  have b6 : v 6 := u14x0 (d11267 v h) b21 (neg2 b36) b90 b91 (neg2 b54) b35 (neg2 b85) b43 b47 (neg2 b40) b41 b7 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b61 : ¬ v 61 := u6x0 (d11248 v h) (neg2 b54) b90 b33 b35 b70
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b68 : ¬ v 68 := u10x0 (d11259 v h) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b56) b91 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b71 : ¬ v 71 := u9x0 (d11260 v h) b68 b33 (neg2 b56) (neg2 b54) b35 (neg2 b85) b43 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b82 : v 82 := u5x3 h.g28.c4736 (neg2 b56) b43 b75 (neg2 b85)
  have b63 : ¬ v 63 := u4x0 h.g40.c7377 b47 b33 (neg2 b82)
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b88 : ¬ v 88 := u5x0 h.g18.c3430 b32 b33 b63 b70
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  exact u4x4 h.g46.c8155 b28 b35 b81 b88

theorem d11269 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 82 ∨ v 56 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 54 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u4x1 h.g33.c5996 (neg2 b54) b82 (neg2 b87)
  have b38 : v 38 := u5x1 h.g22.c3877 (neg2 b87) b56 b41 b70
  exact u4x4 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31) (neg2 b38)

theorem d11270 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u7x0 (d11263 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b21 : ¬ v 21 := u5x0 (d11264 v h) (neg2 b36) (neg2 b40) b70 (neg2 b48)
  have b6 : v 6 := u14x0 (d11267 v h) b21 (neg2 b36) b90 b91 (neg2 b54) b35 (neg2 b85) b43 b47 (neg2 b40) b41 b7 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b61 : ¬ v 61 := u6x0 (d11248 v h) (neg2 b54) b90 b33 b35 b70
  have b56 : ¬ v 56 := u8x0 (d11268 v h) (neg2 b36) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b57 : ¬ v 57 := u5x3 h.g7.c904 (neg2 b85) b1 b56 b70
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  have b87 : ¬ v 87 := u8x0 (d11269 v h) b82 b56 (neg2 b29) (neg2 b36) (neg2 b54) b41 b70
  have b84 : ¬ v 84 := u4x2 h.g46.c8131 b21 b35 b87
  have b77 : v 77 := u5x2 h.g30.c4951 (neg2 b64) b1 b84 b91
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  exact u7x7 (d11117 v h) b21 (neg2 b77) b50 b57 b61 (neg2 b36) (neg2 b40)

theorem d11271 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d11270 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b29 : v 29 := u5x2 (d9700 v h) b36 (neg2 b85) b43 b70
  have b90 : ¬ v 90 := u7x0 (d11263 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b61 : ¬ v 61 := u6x0 (d11248 v h) (neg2 b54) b90 b33 b35 b70
  have b68 : v 68 := u4x3 h.g24.c4240 (neg2 b75) b47 b61
  have b84 : v 84 := u4x2 h.g41.c7507 (neg2 b68) b33 b91
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b57 : ¬ v 57 := u5x0 h.g48.c8374 b7 b35 (neg2 b84) b90
  have b89 : v 89 := u4x3 h.g47.c8293 (neg2 b54) b35 (neg2 b84)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b64 : v 64 := u4x3 h.g23.c4024 b43 b47 b57
  have b63 : v 63 := u4x2 h.g18.c3457 (neg2 b89) b33 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8017 b41 (neg2 b76) b91
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b83 : v 83 := u5x3 h.g40.c7372 (neg2 b63) b47 b33 b90
  have b27 : v 27 := u4x1 h.g14.c2797 (neg2 b83) b55 b69
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  exact u7x7 (d9323 v h) b50 b57 (neg2 b63) b43 (neg2 b48) b22 (neg2 b27)

theorem d11272 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b90 : ¬ v 90 := u7x0 (d11263 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x0 (d11270 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b33 : v 33 := u7x0 (d11271 v h) b91 (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b68 : v 68 := u4x3 h.g24.c4240 (neg2 b75) b47 b61
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b4 : ¬ v 4 := u9x6 (d8940 v h) (neg2 b68) b47 (neg2 b75) b1 (neg2 b32) b55 b84 (neg2 b85)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g3.c394 (neg2 b32) (neg2 b33) (neg2 b40)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d11273 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b91 : v 91 := u6x0 (d11272 v h) (neg2 b54) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b63 : v 63 := u4x3 h.g19.c3504 (neg2 b91) b35 (neg2 b54)
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b61 : ¬ v 61 := u5x3 h.g19.c3505 (neg2 b91) b35 (neg2 b54) b70
  have b82 : v 82 := u4x2 h.g47.c8291 (neg2 b54) b35 (neg2 b91)
  have b76 : v 76 := u4x2 h.g30.c4929 (neg2 b63) b43 (neg2 b78)
  have b69 : v 69 := u5x4 h.g25.c4324 (neg2 b78) b43 b47 (neg2 b63)
  have b33 : v 33 := u4x2 h.g40.c7377 (neg2 b63) b47 (neg2 b82)
  have b55 : ¬ v 55 := u5x2 h.g21.c3773 (neg2 b76) b41 b61 (neg2 b69)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  exact u5x5 h.g6.c720 (neg2 b78) b1 b55 b6 b7

theorem d11274 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 91 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b54 : ¬ v 54 := u5x0 (d11273 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b64 : ¬ v 64 := u5x0 h.g44.c7873 b6 b77 b41 b91
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b83 : v 83 := u5x3 h.g48.c8371 (neg2 b57) b7 b35 b90
  have b84 : ¬ v 84 := u5x3 h.g48.c8374 (neg2 b57) b7 b35 b90
  have b89 : ¬ v 89 := u6x0 (d10960 v h) b41 (neg2 b29) b63 (neg2 b36) b70
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : v 75 := u5x2 h.g44.c7816 (neg2 b55) b41 (neg2 b83) b89
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b45 : ¬ v 45 := u4x1 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b48)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b44 : ¬ v 44 := u4x1 h.g3.c409 (neg2 b30) (neg2 b34) (neg2 b48)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d11275 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 6 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 85 ∨ v 47 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g40.c7377 b47 b33 (neg2 b82)
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d11276 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 91 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b6 : v 6 := u8x0 (d11274 v h) b91 (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b82 : ¬ v 82 := u10x0 (d11275 v h) (neg2 b6) (neg2 b36) b33 (neg2 b85) b47 (neg2 b40) (neg2 b42) (neg2 b5) b70
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b68 : ¬ v 68 := u10x0 (d11259 v h) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b56) b91 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b71 : ¬ v 71 := u5x2 h.g28.c4745 (neg2 b56) b43 b82 (neg2 b85)
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b61 : v 61 := u4x2 h.g24.c4240 (neg2 b75) b47 b68
  exact u4x4 h.g16.c3138 b32 b33 (neg2 b61) b35

theorem d11277 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 56 ∨ v 78 ∨ v 21 ∨ v 54 ∨ v 35 ∨ ¬ v 40 ∨ v 41 ∨ v 7 ∨ ¬ v 5 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b87 : v 87 := u4x3 h.g46.c8131 b21 b35 (neg2 b84)
  have b71 : ¬ v 71 := u5x0 h.g4.c525 b1 b54 b61 b7
  have b38 : v 38 := u5x1 h.g22.c3877 (neg2 b87) b56 b41 b70
  have b3 : v 3 := u4x0 h.g32.c5789 b71 b78 (neg2 b87)
  exact u4x4 h.g0.c97 (neg2 b3) (neg2 b38) (neg2 b5) (neg2 b40)

theorem d11278 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b21 : ¬ v 21 := u5x0 (d11264 v h) (neg2 b36) (neg2 b40) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b54 : ¬ v 54 := u5x0 (d11273 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b6 : v 6 := u8x0 (d11274 v h) b91 (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b56 : ¬ v 56 := u8x0 (d11276 v h) b91 (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b63 : v 63 := u5x3 h.g7.c901 (neg2 b85) b1 b56 b70
  have b64 : v 64 := u4x3 h.g23.c4027 b43 b47 (neg2 b63)
  have b84 : ¬ v 84 := u11x0 (d11277 v h) b56 b78 b21 b54 b35 (neg2 b40) b41 b7 (neg2 b5) b70
  have b71 : ¬ v 71 := u5x2 h.g30.c4961 (neg2 b64) b1 b84 (neg2 b85)
  have b77 : v 77 := u5x2 h.g30.c4951 (neg2 b64) b1 b84 b91
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  exact u4x4 h.g16.c3138 b32 b33 (neg2 b61) b35

theorem d11279 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 36 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u7x0 (d11278 v h) (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b54 : ¬ v 54 := u5x0 (d11273 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b91 : v 91 := u8x1 (d11274 v h) b6 (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b63 : ¬ v 63 := u5x0 h.g30.c4928 b43 b76 (neg2 b78) (neg2 b85)
  exact u4x4 h.g19.c3513 (neg2 b91) b35 b33 b63

theorem d11280 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b29 : v 29 := u8x0 (d11116 v h) b33 b47 b43 (neg2 b85) b35 b7 b70
  have b54 : ¬ v 54 := u5x0 (d11273 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b78 : v 78 := u7x0 (d11278 v h) (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b6 : v 6 := u7x0 (d11279 v h) (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b64 : ¬ v 64 := u5x0 h.g30.c4955 b1 b77 (neg2 b78) (neg2 b85)
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4027 b43 b47 b64
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  exact u8x8 (d11276 v h) (neg2 b56) b91 (neg2 b36) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)

theorem d11281 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 36 ∨ v 54 ∨ ¬ v 85 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  exact u5x5 h.g30.c4958 (neg2 b64) b1 b77 b36 (neg2 b85)

theorem d11282 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 78 ∨ ¬ v 6 ∨ v 71 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u4x0 h.g0.c77 (neg2 b31) (neg2 b6) (neg2 b34)
  have b45 : ¬ v 45 := u4x1 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b48)
  exact u4x4 h.g33.c5790 b3 b71 b78 b45

theorem d11283 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 6 ∨ ¬ v 75 ∨ v 55 ∨ v 36 ∨ v 33 ∨ v 54 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b31 : ¬ v 31 := u6x0 (d11282 v h) b78 (neg2 b6) b71 (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g15.c3111 b31 b33 b35
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b68 : v 68 := u4x3 h.g24.c4240 (neg2 b75) b47 b61
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b84 : v 84 := u4x2 h.g41.c7507 (neg2 b68) b33 b91
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  exact u4x4 h.g7.c879 (neg2 b84) b7 b55 (neg2 b57)

theorem d11284 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u5x0 (d11273 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b36 : ¬ v 36 := u6x0 (d11280 v h) b33 (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b6 : v 6 := u7x0 (d11281 v h) b36 b54 (neg2 b85) b41 b7 b70
  have b78 : v 78 := u14x0 (d11283 v h) (neg2 b6) (neg2 b75) b55 b36 b33 b54 b35 (neg2 b34) (neg2 b85) b43 b47 b7 (neg2 b48)
  have b77 : v 77 := u8x0 (d9375 v h) b43 b1 (neg2 b78) (neg2 b56) b55 b36 (neg2 b85)
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g17.c3327 b35 b33 (neg2 b61)
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  exact u4x4 h.g41.c7509 (neg2 b68) b33 b84 b47

theorem d11285 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b54 : ¬ v 54 := u5x0 (d11273 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b33 : v 33 := u5x0 (d11284 v h) (neg2 b34) (neg2 b40) b70 (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b71 : ¬ v 71 := u5x0 h.g4.c531 b1 b54 b6 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b36 : v 36 := u7x1 (d11281 v h) b6 b54 (neg2 b85) b41 b7 b70
  have b29 : ¬ v 29 := u4x0 h.g3.c382 (neg2 b36) (neg2 b33) (neg2 b40)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b32 : ¬ v 32 := u4x0 h.g3.c394 (neg2 b39) (neg2 b33) (neg2 b40)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d11286 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 35 ∨ v 34 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b91 : ¬ v 91 := u5x0 h.g19.c3517 b35 b33 b34 b70
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b63 : ¬ v 63 := u5x0 h.g40.c7372 b47 b33 b83 b90
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b56 : v 56 := u5x2 h.g7.c901 (neg2 b85) b1 b63 b70
  exact u5x5 h.g28.c4736 (neg2 b56) b43 b75 b82 (neg2 b85)

theorem d11287 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 35 ∨ v 34 ∨ ¬ v 85 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b63 : v 63 := u5x3 h.g7.c912 (neg2 b85) b1 (neg2 b50) b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  exact u4x4 h.g26.c4432 (neg2 b82) b47 (neg2 b63) b69

theorem d11288 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 35 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 (d11285 v h) (neg2 b40) b70 (neg2 b48)
  have b33 : v 33 := u8x0 (d11286 v h) b35 b34 (neg2 b85) b43 b47 b41 b70
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b29 : v 29 := u9x0 (d11287 v h) b35 b34 (neg2 b85) b43 b47 b41 b7 b70
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g40.c7365 b47 (neg2 b75) b83
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b6 : v 6 := u8x0 (d11240 v h) b35 b34 (neg2 b85) b36 b41 b7 b70
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b20 : v 20 := u4x0 h.g42.c7649 b34 b41 (neg2 b90)
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b21 : ¬ v 21 := u4x2 h.g2.c315 (neg2 b20) (neg2 b48) (neg2 b49)
  have b15 : v 15 := u4x0 h.g10.c1740 b50 b57 b21
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  exact u4x4 h.g2.c236 (neg2 b15) (neg2 b22) (neg2 b20) (neg2 b27)

theorem d11289 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u4x0 (d11285 v h) (neg2 b40) b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b33 : v 33 := u8x0 (d11286 v h) b35 b34 (neg2 b85) b43 b47 b41 b70
  have b29 : v 29 := u9x0 (d11287 v h) b35 b34 (neg2 b85) b43 b47 b41 b7 b70
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b63 : ¬ v 63 := u4x0 h.g40.c7365 b47 (neg2 b75) b83
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  have b90 : ¬ v 90 := u5x0 (d11288 v h) b35 (neg2 b40) b70 (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b68 : v 68 := u4x3 h.g24.c4240 (neg2 b75) b47 b61
  have b91 : ¬ v 91 := u4x0 h.g19.c3510 b35 (neg2 b54) b34
  exact u4x4 h.g45.c7999 (neg2 b68) b34 b41 b91

theorem d11290 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d11242 v h) (neg2 b40) b70 (neg2 b48)
  have b85 : v 85 := u4x0 (d11256 v h) (neg2 b40) b70 (neg2 b48)
  have b34 : ¬ v 34 := u4x0 (d11285 v h) (neg2 b40) b70 (neg2 b48)
  have b35 : v 35 := u4x0 (d11289 v h) (neg2 b40) b70 (neg2 b48)
  have b36 : ¬ v 36 := u7x3 (d10789 v h) (neg2 b35) (neg2 b40) b34 (neg2 b85) (neg2 b42) b70
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b56 : v 56 := u5x2 h.g21.c3823 (neg2 b85) b36 b41 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b75 : v 75 := u5x2 h.g28.c4742 (neg2 b56) b43 b36 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b63 : ¬ v 63 := u5x0 (d11046 v h) (neg2 b75) b33 b34 b47
  have b50 : ¬ v 50 := u5x2 h.g7.c910 (neg2 b85) b1 b63 b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b77 : v 77 := u5x2 h.g30.c4958 (neg2 b64) b1 b36 (neg2 b85)
  exact u4x4 h.g5.c687 (neg2 b77) b7 b54 b61

theorem d11291 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 34 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b43 : ¬ v 43 := u5x2 (d11226 v h) (neg2 b34) b85 b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  exact u5x5 h.g25.c4321 (neg2 b78) b43 b47 b62 b69

theorem d11292 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 43 ∨ ¬ v 85 ∨ v 35 ∨ v 40 ∨ v 41 ∨ v 7 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b57 : v 57 := u4x2 h.g22.c4006 b43 b50 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4009 b43 b50 b64
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  exact u4x4 h.g21.c3760 (neg2 b75) b40 b41 b68

theorem d11293 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 91 ∨ ¬ v 54 ∨ ¬ v 34 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b84 : ¬ v 84 := u4x2 h.g47.c8293 (neg2 b54) b35 b89
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b85 : v 85 := u4x0 (d11291 v h) (neg2 b34) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b33 : v 33 := u8x0 (d11292 v h) b43 (neg2 b85) b35 b40 b41 b7 b70
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b29 : v 29 := u4x1 h.g31.c5078 (neg2 b68) b84 (neg2 b85)
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b75 : v 75 := u4x2 h.g36.c6687 (neg2 b56) b46 b39
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  exact u4x4 h.g40.c7344 (neg2 b62) b40 (neg2 b75) b47

theorem d11294 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 68 ∨ ¬ v 82 ∨ ¬ v 54 ∨ ¬ v 56 ∨ v 47 ∨ ¬ v 33 ∨ ¬ v 85 ∨ v 40 ∨ v 41 ∨ ¬ v 42 ∨ ¬ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b76 : ¬ v 76 := u5x0 h.g21.c3781 b41 b40 b61 b68
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b29 : v 29 := u5x1 h.g17.c3340 (neg2 b85) (neg2 b54) b63 b70
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b74 : ¬ v 74 := u5x0 h.g24.c4213 b46 b47 b61 b68
  have b81 : ¬ v 81 := u5x3 h.g36.c6700 (neg2 b56) b46 b32 b89
  exact u7x7 (d9501 v h) b74 b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)

theorem d11295 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 54 ∨ v 47 ∨ v 6 ∨ ¬ v 85 ∨ v 35 ∨ v 40 ∨ v 41 ∨ ¬ v 42 ∨ v 7 ∨ ¬ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b33 : v 33 := u8x0 (d11292 v h) b43 (neg2 b85) b35 b40 b41 b7 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b61 : v 61 := u13x0 (d11294 v h) b68 (neg2 b82) (neg2 b54) (neg2 b56) b47 (neg2 b33) (neg2 b85) b40 b41 (neg2 b42) (neg2 b49) b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  exact u4x4 h.g7.c855 (neg2 b83) b6 b55 b7

theorem d11296 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 34 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x0 (d11291 v h) (neg2 b34) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b33 : v 33 := u8x0 (d11292 v h) b43 (neg2 b85) b35 b40 b41 b7 b70
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b68 : v 68 := u12x0 (d11295 v h) (neg2 b54) b47 b6 (neg2 b85) b35 b40 b41 (neg2 b42) b7 (neg2 b49) b70
  have b91 : v 91 := u6x1 (d11293 v h) (neg2 b68) (neg2 b54) (neg2 b34) b70 (neg2 b48)
  have b63 : v 63 := u4x3 h.g19.c3504 (neg2 b91) b35 (neg2 b54)
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  exact u4x4 h.g28.c4740 (neg2 b56) b43 b75 (neg2 b78)

theorem d11297 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u4x0 (d11291 v h) (neg2 b34) b70 (neg2 b48)
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b33 : v 33 := u8x0 (d11292 v h) b43 (neg2 b85) b35 b40 b41 b7 b70
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g7.c916 (neg2 b85) b1 b6 b70
  have b56 : v 56 := u5x2 h.g7.c907 (neg2 b85) b1 b6 b70
  have b54 : ¬ v 54 := u4x0 (d11296 v h) (neg2 b34) b70 (neg2 b48)
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b76 : ¬ v 76 := u4x0 h.g5.c666 b6 b54 b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b78 : ¬ v 78 := u5x0 h.g25.c4321 b43 b47 b62 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b64 : ¬ v 64 := u5x0 h.g44.c7873 b6 b77 b41 b91
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d11298 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 35 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b34 : ¬ v 34 := u3x0 (d11297 v h) b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b29 : v 29 := u7x1 (d10713 v h) b40 (neg2 b78) b7 b34 b41 b70
  have b62 : v 62 := u5x3 h.g6.c714 (neg2 b78) b1 b55 b7
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b33 : v 33 := u4x2 h.g40.c7353 (neg2 b62) b40 b47
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b91 : v 91 := u5x4 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b41
  have b56 : v 56 := u5x2 h.g19.c3500 (neg2 b91) b35 b34 (neg2 b68)
  have b43 : v 43 := u4x1 h.g28.c4740 (neg2 b56) b75 (neg2 b78)
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b45 : ¬ v 45 := u7x0 (d10624 v h) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b31 : v 31 := u4x1 h.g34.c6375 (neg2 b68) b84 b45
  have b3 : v 3 := u5x1 h.g34.c6249 (neg2 b64) b77 b84 b45
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d11299 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b34 : ¬ v 34 := u3x0 (d11297 v h) b70 (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b5 : v 5 := u3x0 (d10671 v h) b70 (neg2 b48)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b57 : ¬ v 57 := u5x0 h.g48.c8371 b7 b35 b83 b90
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b85 : v 85 := u4x0 (d11298 v h) b35 b70 (neg2 b48)
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b64 : ¬ v 64 := u5x0 h.g30.c4952 b1 b77 b84 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b50 : v 50 := u4x1 h.g22.c4006 b43 b57 b64
  have b47 : v 47 := u4x1 h.g23.c4024 b43 b57 b64
  have b6 : v 6 := u5x3 h.g7.c918 (neg2 b85) b1 (neg2 b50) b7
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d11300 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 85 ∨ ¬ v 35 ∨ v 34 ∨ v 40 ∨ v 41 ∨ ¬ v 42 ∨ v 7 ∨ ¬ v 49 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b78 : ¬ v 78 := u7x2 (d10713 v h) b40 b29 b7 b34 b41 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  exact u5x5 h.g4.c525 (neg2 b71) b1 b54 b61 b7

end Cached8101.SevenCore
