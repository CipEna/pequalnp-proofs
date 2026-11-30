import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup13

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12711 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 33 ∨ ¬ v 41 ∨ v 63 ∨ ¬ v 5 ∨ ¬ v 82 ∨ ¬ v 77 ∨ v 68 ∨ ¬ v 6 ∨ v 70 ∨ ¬ v 85 ∨ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b21 : v 21 := u8x0 (d11148 v h) (neg2 b82) b62 (neg2 b77) b68 b54 (neg2 b6) (neg2 b5)
  have b35 : ¬ v 35 := u9x0 (d12709 v h) (neg2 b21) (neg2 b33) b63 (neg2 b5) (neg2 b6) b70 (neg2 b85) (neg2 b29)
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b19 : v 19 := u6x0 (d12710 v h) (neg2 b90) (neg2 b41) b63 b70 (neg2 b85)
  have b26 : ¬ v 26 := u7x0 (d11145 v h) (neg2 b19) (neg2 b21) (neg2 b77) b54 (neg2 b6) (neg2 b5)
  have b22 : v 22 := u5x1 h.g14.c2863 (neg2 b85) b26 b63 b70
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d12712 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 68 ∨ v 76 ∨ ¬ v 6 ∨ v 70 ∨ v 47 ∨ ¬ v 85 ∨ v 78 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b82 : v 82 := u11x0 (d12708 v h) (neg2 b77) b76 (neg2 b6) b70 b47 (neg2 b85) b78 b34 b42 (neg2 b29)
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b63 : ¬ v 63 := u4x0 h.g40.c7359 b47 b76 (neg2 b82)
  have b41 : v 41 := u4x1 h.g45.c8026 (neg2 b69) b34 b91
  have b50 : ¬ v 50 := u4x1 (d11552 v h) b63 (neg2 b85) b70
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b33 : v 33 := u5x0 (d9269 v h) b40 (neg2 b82) b91 b62
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b54 : v 54 := u14x0 (d12711 v h) (neg2 b33) (neg2 b41) b63 (neg2 b5) (neg2 b82) (neg2 b77) b68 (neg2 b6) b70 (neg2 b85) b62 b42 (neg2 b29)
  have b35 : v 35 := u4x1 h.g47.c8296 (neg2 b54) b42 b89
  have b19 : ¬ v 19 := u7x0 (d11220 v h) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)
  have b21 : ¬ v 21 := u9x1 (d12709 v h) (neg2 b35) (neg2 b33) b63 (neg2 b5) (neg2 b6) b70 (neg2 b85) (neg2 b29)
  exact u4x4 h.g11.c2136 (neg2 b82) b19 b62 b21

theorem d12713 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 77 ∨ ¬ v 6 ∨ v 48 ∨ v 47 ∨ v 62 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  exact u6x6 (d12317 v h) (neg2 b69) b77 (neg2 b6) b47 (neg2 b5) b48

theorem d12714 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 85 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b70 : ¬ v 70 := u9x0 (d12707 v h) b47 (neg2 b85) b84 b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b77 : ¬ v 77 := u13x0 (d12712 v h) b68 b76 (neg2 b6) b70 b47 (neg2 b85) b78 b34 b62 b42 (neg2 b29) b7
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b82 : ¬ v 82 := u7x0 (d12713 v h) b77 (neg2 b6) b48 b47 b62 b7
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b63 : v 63 := u4x0 (d11556 v h) b56 (neg2 b85) b70
  have b49 : v 49 := u4x1 h.g49.c8523 (neg2 b63) b76 b42
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  exact u4x4 h.g17.c3285 (neg2 b83) b34 b55 b35

theorem d12715 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 76 ∨ v 90 ∨ ¬ v 63 ∨ ¬ v 47 ∨ v 55 ∨ v 34 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b43 : v 43 := u4x1 h.g30.c4926 (neg2 b63) b76 b83
  have b46 : v 46 := u5x1 h.g37.c6868 (neg2 b63) b76 b83 b90
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  exact u4x4 h.g16.c3141 b32 b33 b34 b35

theorem d12716 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 13 ∨ v 91 ∨ ¬ v 69 ∨ v 57 ∨ ¬ v 85 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b41 : v 41 := u4x1 h.g45.c8008 (neg2 b69) b77 b91
  have b40 : v 40 := u5x1 h.g41.c7516 (neg2 b69) b77 b84 b91
  have b12 : ¬ v 12 := u4x0 h.g1.c208 (neg2 b40) (neg2 b13) (neg2 b41)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  exact u4x4 h.g8.c1108 b8 b12 b57 b64

theorem d12717 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 70 ∨ ¬ v 47 ∨ ¬ v 85 ∨ v 84 ∨ v 55 ∨ v 34 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b56 (neg2 b85) b70
  have b63 : v 63 := u4x0 (d11556 v h) b56 (neg2 b85) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b49 : v 49 := u4x1 h.g49.c8523 (neg2 b63) b76 b42
  have b35 : v 35 := u8x0 (d12715 v h) b76 b90 (neg2 b63) (neg2 b47) b55 b34 (neg2 b29)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u5x0 h.g24.c4120 b43 b54 b48 b68
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b69 : v 69 := u4x3 h.g17.c3301 (neg2 b83) b34 b33
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b77 : v 77 := u7x0 (d12716 v h) (neg2 b13) b91 (neg2 b69) b57 (neg2 b85) b84
  have b50 : ¬ v 50 := u5x0 h.g47.c8179 b7 (neg2 b77) b42 b89
  have b41 : v 41 := u4x1 h.g45.c8026 (neg2 b69) b34 b91
  have b40 : v 40 := u5x1 h.g41.c7534 (neg2 b69) b33 b84 b91
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u5x5 h.g40.c7399 (neg2 b64) b5 b33 b84 b91

theorem d12718 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 82 ∨ v 48 ∨ ¬ v 47 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b49 : v 49 := u4x3 h.g26.c4446 (neg2 b83) b48 b55
  have b35 : v 35 := u4x3 h.g17.c3285 (neg2 b83) b34 b55
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b54 : ¬ v 54 := u4x0 h.g43.c7809 b34 (neg2 b83) b48
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b71 : ¬ v 71 := u5x0 h.g24.c4120 b43 b54 b48 b68
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  exact u5x5 (d9269 v h) b33 b40 (neg2 b82) b91 b62

theorem d12719 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 56 ∨ v 70 ∨ ¬ v 85 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b63 : v 63 := u4x0 (d11556 v h) b56 (neg2 b85) b70
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b56 (neg2 b85) b70
  have b47 : v 47 := u8x0 (d12714 v h) (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b82 : v 82 := u10x0 (d12717 v h) b70 (neg2 b47) (neg2 b85) b84 b55 b34 b42 (neg2 b29) b7
  have b83 : ¬ v 83 := u10x0 (d12718 v h) (neg2 b82) b48 (neg2 b47) b55 b34 b62 b42 (neg2 b29) b7
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b69 : v 69 := u5x4 h.g16.c3256 (neg2 b82) b33 b55 b34
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b50 : ¬ v 50 := u5x0 h.g46.c8171 b7 b75 b42 (neg2 b91)
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b43 : v 43 := u5x1 h.g30.c4933 (neg2 b63) (neg2 b71) b83 b90
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b32 : ¬ v 32 := u6x0 (d10819 v h) (neg2 b69) b77 (neg2 b29) (neg2 b36) (neg2 b43)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b88 : ¬ v 88 := u5x0 h.g18.c3436 b32 b33 b34 b70
  exact u4x4 h.g39.c7189 b26 b33 b40 b88

theorem d12720 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 70 ∨ ¬ v 85 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : v 47 := u8x0 (d12714 v h) (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b82 : v 82 := u10x0 (d12717 v h) b70 (neg2 b47) (neg2 b85) b84 b55 b34 b42 (neg2 b29) b7
  have b83 : ¬ v 83 := u10x0 (d12718 v h) (neg2 b82) b48 (neg2 b47) b55 b34 b62 b42 (neg2 b29) b7
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b63 : v 63 := u4x0 (d11556 v h) b56 (neg2 b85) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b33 : v 33 := u10x0 (d12719 v h) b56 b70 (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b71 : ¬ v 71 := u5x2 h.g30.c4933 (neg2 b63) b43 b83 b90
  have b76 : v 76 := u4x2 h.g30.c4926 (neg2 b63) b43 b83
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d12721 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 56 ∨ v 83 ∨ ¬ v 5 ∨ ¬ v 82 ∨ v 68 ∨ ¬ v 6 ∨ v 70 ∨ ¬ v 47 ∨ ¬ v 85 ∨ v 84 ∨ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4264 b48 (neg2 b56) b68
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u4x3 h.g23.c4023 b43 (neg2 b56) b48
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b77 : v 77 := u4x3 (d11589 v h) (neg2 b64) (neg2 b85) b84
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  exact u14x14 (d12711 v h) b54 (neg2 b33) (neg2 b41) b63 (neg2 b5) (neg2 b82) (neg2 b77) b68 (neg2 b6) b70 (neg2 b85) b62 b42 (neg2 b29)

theorem d12722 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 85 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u8x0 (d12714 v h) (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b82 : v 82 := u10x0 (d12717 v h) b70 (neg2 b47) (neg2 b85) b84 b55 b34 b42 (neg2 b29) b7
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b83 : ¬ v 83 := u10x0 (d12718 v h) (neg2 b82) b48 (neg2 b47) b55 b34 b62 b42 (neg2 b29) b7
  have b56 : v 56 := u9x0 (d12720 v h) b70 (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b33 : ¬ v 33 := u15x0 (d12721 v h) (neg2 b41) (neg2 b56) b83 (neg2 b5) (neg2 b82) b68 (neg2 b6) b70 (neg2 b47) (neg2 b85) b84 b62 b42 (neg2 b29)
  have b35 : v 35 := u4x3 h.g17.c3270 (neg2 b82) b33 b62
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b49 : v 49 := u4x1 h.g47.c8334 (neg2 b56) b75 b42
  have b43 : v 43 := u5x1 h.g24.c4123 (neg2 b71) (neg2 b56) b61 b68
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12723 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 47 ∨ v 84 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b91 : ¬ v 91 := u4x0 h.g22.c4005 b42 b40 b41
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b46 : v 46 := u5x1 h.g38.c7057 (neg2 b70) b77 b84 b91
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d12725 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ v 71 ∨ v 43 ∨ ¬ v 70 ∨ ¬ v 85 ∨ v 78 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  exact u5x5 h.g47.c8179 (neg2 b50) b7 (neg2 b77) b42 b89

theorem d12726 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b47 : v 47 := u8x0 (d12714 v h) (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b70 : v 70 := u8x0 (d12722 v h) (neg2 b85) b55 b34 b62 b42 (neg2 b29) b7
  have b48 : v 48 := u4x1 h.g45.c8049 (neg2 b70) b34 b84
  have b43 : ¬ v 43 := u6x0 (d12723 v h) (neg2 b48) (neg2 b70) (neg2 b47) b84 b42
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b5 : v 5 := u9x0 (d12725 v h) (neg2 b77) b71 b43 (neg2 b70) (neg2 b85) b78 b42 b7
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b50 : ¬ v 50 := u4x0 (d11578 v h) (neg2 b85) b6 b7
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b90
  exact u5x5 h.g6.c849 (neg2 b83) b6 b55 b62 b7

theorem d12727 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 77 ∨ ¬ v 71 ∨ v 84 ∨ v 34 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u4x1 h.g45.c8049 (neg2 b70) b34 b84
  have b47 : v 47 := u4x1 h.g41.c7545 (neg2 b70) b77 b84
  have b43 : v 43 := u4x1 h.g31.c5124 (neg2 b70) (neg2 b71) b84
  exact u6x6 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) (neg2 b47) b84 b42

theorem d12728 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 47 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b85 : ¬ v 85 := u7x0 (d12726 v h) b55 b34 b62 b42 (neg2 b29) b7
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b70 : ¬ v 70 := u6x0 (d12727 v h) b77 (neg2 b71) b84 b34 b42
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b83 : ¬ v 83 := u5x0 h.g26.c4440 b48 b55 b62 b49
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b69 : v 69 := u5x4 h.g16.c3256 (neg2 b82) b33 b55 b34
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b32 : ¬ v 32 := u6x0 (d10819 v h) (neg2 b69) b77 (neg2 b29) (neg2 b36) (neg2 b43)
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  have b46 : v 46 := u5x1 h.g37.c6886 (neg2 b63) b32 b83 b90
  have b39 : v 39 := u5x3 h.g35.c6631 (neg2 b54) b32 b75 b89
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d12729 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b85 : ¬ v 85 := u7x0 (d12726 v h) b55 b34 b62 b42 (neg2 b29) b7
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b70 : ¬ v 70 := u6x0 (d12727 v h) b77 (neg2 b71) b84 b34 b42
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b43 : ¬ v 43 := u8x0 (d12728 v h) (neg2 b47) b55 b34 b62 b42 (neg2 b29) b7
  have b56 : ¬ v 56 := u5x2 h.g24.c4129 (neg2 b71) b43 b48 b68
  have b64 : ¬ v 64 := u4x0 (d11699 v h) (neg2 b71) b84 b43
  have b54 : v 54 := u5x2 h.g24.c4120 (neg2 b71) b43 b48 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b63 : ¬ v 63 := u5x0 h.g30.c4933 b43 (neg2 b71) b83 b90
  have b61 : v 61 := u4x2 (d11616 v h) (neg2 b71) b68 (neg2 b50)
  have b5 : v 5 := u5x1 h.g6.c831 (neg2 b82) (neg2 b50) b62 b7
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b91 : ¬ v 91 := u5x0 h.g22.c3997 b42 b40 b63 b70
  have b33 : v 33 := u4x1 h.g40.c7321 (neg2 b61) (neg2 b82) b90
  have b31 : v 31 := u4x1 h.g34.c6184 (neg2 b61) b83 b90
  have b30 : v 30 := u4x1 h.g32.c5536 (neg2 b61) b83 b90
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b44 : ¬ v 44 := u4x1 h.g3.c408 (neg2 b30) (neg2 b33) (neg2 b47)
  have b19 : v 19 := u5x1 h.g11.c2116 (neg2 b82) b55 b62 b69
  have b80 : ¬ v 80 := u5x0 h.g25.c4365 b45 b55 b48 b49
  have b73 : ¬ v 73 := u4x1 h.g33.c5799 b3 b78 b45
  have b16 : v 16 := u4x0 h.g31.c5169 b73 b80 b44
  exact u4x4 h.g2.c261 (neg2 b16) (neg2 b30) (neg2 b19) (neg2 b33)

theorem d12730 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b85 : ¬ v 85 := u7x0 (d12726 v h) b55 b34 b62 b42 (neg2 b29) b7
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b70 : ¬ v 70 := u6x0 (d12727 v h) b77 (neg2 b71) b84 b34 b42
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b47 : ¬ v 47 := u7x0 (d12729 v h) b55 b34 b62 b42 (neg2 b29) b7
  have b43 : v 43 := u5x1 h.g24.c4138 (neg2 b71) b47 b48 b68
  have b82 : ¬ v 82 := u7x0 (d12713 v h) b77 (neg2 b6) b48 b47 b62 b7
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b83 : ¬ v 83 := u5x0 h.g26.c4440 b48 b55 b62 b49
  have b45 : v 45 := u4x0 h.g23.c4086 b47 b48 b49
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b61 : v 61 := u4x2 (d11612 v h) (neg2 b71) b68 b54
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  exact u4x4 h.g34.c6184 (neg2 b61) b31 b83 b90

theorem d12731 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 90 ∨ v 83 ∨ ¬ v 43 ∨ v 47 ∨ v 48 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u4x1 h.g48.c8485 (neg2 b61) b42 b90
  have b30 : v 30 := u4x1 h.g32.c5536 (neg2 b61) b83 b90
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u4x4 h.g23.c4059 b44 b47 b48 b49

theorem d12732 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 77 ∨ ¬ v 43 ∨ v 47 ∨ v 48 ∨ v 34 ∨ v 62 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b49 : v 49 := u4x3 h.g26.c4431 (neg2 b82) b47 b62
  have b32 : ¬ v 32 := u6x0 (d10819 v h) (neg2 b69) b77 (neg2 b29) (neg2 b36) (neg2 b43)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  exact u4x4 h.g16.c3132 b32 (neg2 b54) b34 b35

theorem d12733 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 61 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 47 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : v 83 := u8x2 (d12731 v h) (neg2 b61) b90 (neg2 b43) b47 b48 b42 (neg2 b29)
  have b35 : v 35 := u4x1 h.g48.c8485 (neg2 b61) b42 b90
  have b49 : v 49 := u4x3 h.g26.c4464 (neg2 b83) b48 b47
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12734 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 77 ∨ ¬ v 43 ∨ v 47 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b54 : ¬ v 54 := u8x0 (d12732 v h) b77 (neg2 b43) b47 b48 b34 b62 (neg2 b29)
  have b61 : v 61 := u4x0 (d11613 v h) (neg2 b71) b7 b54
  have b6 : v 6 := u4x3 (d11660 v h) b54 (neg2 b71) b7
  have b82 : ¬ v 82 := u7x0 (d12713 v h) b77 (neg2 b6) b48 b47 b62 b7
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  exact u7x7 (d12733 v h) b90 (neg2 b61) (neg2 b29) (neg2 b43) b47 b48 b42

theorem d12735 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 43 ∨ v 47 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b54 : ¬ v 54 := u8x0 (d12732 v h) b77 (neg2 b43) b47 b48 b34 b62 (neg2 b29)
  have b71 : ¬ v 71 := u10x0 (d12734 v h) b77 (neg2 b43) b47 b70 b34 b62 b42 (neg2 b29) b7
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b75 : ¬ v 75 := u4x2 h.g40.c7365 (neg2 b63) b47 b83
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b56 (neg2 b85) b70
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b52 : ¬ v 52 := u5x0 h.g28.c4628 b15 b75 b82 (neg2 b85)
  have b59 : ¬ v 59 := u5x3 h.g11.c2200 (neg2 b85) b15 b56 b70
  have b31 : v 31 := u4x0 h.g15.c3096 b52 b34 b35
  have b38 : v 38 := u4x0 h.g19.c3594 b40 b59 b42
  exact u4x4 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31) (neg2 b38)

theorem d12736 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 47 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b77 : v 77 := u9x0 (d12735 v h) (neg2 b43) b47 b70 b34 b62 b42 (neg2 b29) b7
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b61 : v 61 := u4x3 h.g21.c3801 (neg2 b77) b42 (neg2 b55)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b90 : v 90 := u7x0 (d12733 v h) (neg2 b61) (neg2 b29) (neg2 b43) b47 b48 b42
  have b54 : ¬ v 54 := u5x2 h.g18.c3480 (neg2 b90) b34 (neg2 b61) b35
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b56 : v 56 := u5x2 h.g18.c3469 (neg2 b90) b34 (neg2 b61) b70
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b66 : ¬ v 66 := u4x3 h.g10.c1739 b15 b50 b57
  have b45 : v 45 := u4x0 h.g23.c4084 b47 b48 b66
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  exact u4x4 h.g34.c6379 (neg2 b68) b31 b38 b91

theorem d12737 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 31 ∨ v 83 ∨ ¬ v 68 ∨ ¬ v 61 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b38 : v 38 := u4x2 h.g34.c6379 (neg2 b68) b31 b91
  have b45 : v 45 := u4x3 h.g34.c6186 (neg2 b61) b31 b83
  have b46 : v 46 := u4x3 h.g36.c6834 (neg2 b61) b32 b83
  have b39 : v 39 := u4x2 h.g37.c7027 (neg2 b68) b32 b91
  exact u4x4 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39) (neg2 b46)

theorem d12738 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ v 75 ∨ ¬ v 55 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : v 46 := u4x3 h.g36.c6660 (neg2 b55) b39 b75
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b44 : ¬ v 44 := u4x1 h.g3.c407 (neg2 b30) (neg2 b32) (neg2 b46)
  exact u4x4 h.g32.c5364 (neg2 b55) b37 b75 b44

theorem d12739 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 90 ∨ v 35 ∨ ¬ v 69 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 83 ∨ v 75 ∨ ¬ v 68 ∨ ¬ v 63 ∨ v 40 ∨ ¬ v 61 ∨ ¬ v 89 ∨ v 91 ∨ ¬ v 55 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b80 : ¬ v 80 := u4x2 h.g34.c6376 (neg2 b68) b31 b91
  have b73 : v 73 := u6x0 (d8583 v h) (neg2 b6) (neg2 b5) b80 (neg2 b89) (neg2 b90)
  have b32 : v 32 := u6x0 (d12737 v h) b31 b83 (neg2 b68) (neg2 b61) b91
  have b30 : ¬ v 30 := u5x0 (d12738 v h) (neg2 b32) b75 (neg2 b55) (neg2 b29)
  have b44 : v 44 := u4x1 h.g32.c5592 (neg2 b63) b30 b83
  have b37 : v 37 := u4x2 h.g32.c5731 (neg2 b68) b30 b91
  exact u8x8 (d12376 v h) (neg2 b73) (neg2 b44) (neg2 b37) (neg2 b63) b83 (neg2 b69) b40 b35

theorem d12740 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 88 ∨ v 81 ∨ ¬ v 28 ∨ v 83 ∨ ¬ v 63 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u4x1 h.g32.c5592 (neg2 b63) b30 b83
  have b23 : v 23 := u4x0 h.g31.c5212 b30 b81 b88
  exact u4x4 h.g3.c368 (neg2 b23) (neg2 b44) (neg2 b28) (neg2 b49)

theorem d12741 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 21 ∨ ¬ v 6 ∨ v 54 ∨ ¬ v 5 ∨ v 83 ∨ ¬ v 84 ∨ v 40 ∨ ¬ v 77 ∨ ¬ v 49 ∨ v 47 ∨ v 70 ∨ ¬ v 55 ∨ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b75 : ¬ v 75 := u5x2 h.g40.c7370 (neg2 b63) b47 b40 (neg2 b89)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b59 : v 59 := u4x2 h.g19.c3594 b38 b40 b42
  have b45 : v 45 := u4x3 h.g33.c6012 (neg2 b55) b38 b75
  have b87 : ¬ v 87 := u4x3 h.g33.c6011 (neg2 b55) b38 b75
  have b19 : v 19 := u4x1 h.g12.c2326 (neg2 b89) (neg2 b59) b70
  have b26 : ¬ v 26 := u7x0 (d11145 v h) (neg2 b19) (neg2 b21) (neg2 b77) b54 (neg2 b6) (neg2 b5)
  have b74 : v 74 := u4x1 h.g39.c7173 b26 b40 b47
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b46 : v 46 := u4x1 h.g37.c6879 (neg2 b63) (neg2 b74) b83
  have b18 : ¬ v 18 := u4x0 h.g2.c312 (neg2 b46) (neg2 b21) (neg2 b49)
  have b32 : ¬ v 32 := u4x2 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b46)
  have b81 : ¬ v 81 := u4x2 h.g35.c6511 b18 b32 b87
  have b88 : ¬ v 88 := u5x4 h.g36.c6779 (neg2 b59) b18 b32 b83
  have b30 : v 30 := u7x0 (d12740 v h) b88 b81 (neg2 b28) b83 (neg2 b63) (neg2 b49)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b44 : ¬ v 44 := u4x1 h.g3.c406 (neg2 b30) (neg2 b31) (neg2 b45)
  exact u4x4 h.g32.c5364 (neg2 b55) b37 b75 b44

theorem d12742 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 31 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 68 ∨ ¬ v 63 ∨ v 40 ∨ ¬ v 61 ∨ ¬ v 89 ∨ v 91 ∨ ¬ v 49 ∨ v 47 ∨ v 48 ∨ ¬ v 55 ∨ v 34 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b32 : v 32 := u6x0 (d12737 v h) b31 b83 (neg2 b68) (neg2 b61) b91
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b90 : v 90 := u4x3 h.g34.c6184 (neg2 b61) b31 b83
  have b75 : ¬ v 75 := u5x2 h.g40.c7370 (neg2 b63) b47 b40 (neg2 b89)
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : v 69 := u5x4 h.g26.c4426 (neg2 b82) b47 (neg2 b56) b48
  have b35 : v 35 := u16x2 (d12739 v h) b31 (neg2 b90) (neg2 b69) (neg2 b6) (neg2 b5) b83 b75 (neg2 b68) (neg2 b63) b40 (neg2 b61) (neg2 b89) b91 (neg2 b55) (neg2 b29)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  exact u4x4 h.g36.c6687 (neg2 b56) b46 b75 b39

theorem d12743 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 77 ∨ v 47 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b61 : v 61 := u4x3 h.g21.c3801 (neg2 b77) b42 (neg2 b55)
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b43 : ¬ v 43 := u8x0 (d12736 v h) b47 b70 b34 b62 b42 (neg2 b29) b7
  have b49 : v 49 := u4x3 h.g23.c4032 b43 b47 b48
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b31 : ¬ v 31 := u16x0 (d12741 v h) (neg2 b21) (neg2 b6) b54 (neg2 b5) b83 (neg2 b84) b40 (neg2 b77) (neg2 b49) b47 b70 (neg2 b55) b62 b42 (neg2 b29)
  have b90 : v 90 := u4x3 h.g34.c6184 (neg2 b61) b31 b83
  have b56 : ¬ v 56 := u16x0 (d12742 v h) b31 (neg2 b6) (neg2 b5) (neg2 b68) (neg2 b63) b40 (neg2 b61) (neg2 b89) b91 (neg2 b49) b47 b48 (neg2 b55) b34 (neg2 b29)
  exact u5x5 h.g18.c3469 (neg2 b90) b34 b56 (neg2 b61) b70

theorem d12744 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 47 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b75 : ¬ v 75 := u5x2 h.g40.c7370 (neg2 b63) b47 b40 (neg2 b89)
  have b54 : v 54 := u9x0 (d12743 v h) (neg2 b77) b47 b70 b34 b62 b42 (neg2 b29) b7
  have b32 : v 32 := u4x0 h.g16.c3131 (neg2 b54) b34 (neg2 b68)
  have b30 : v 30 := u4x0 h.g15.c3077 (neg2 b54) b34 (neg2 b68)
  exact u5x5 (d12738 v h) (neg2 b30) (neg2 b32) b75 (neg2 b55) (neg2 b29)

theorem d12745 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 91 ∨ ¬ v 33 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 64 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  exact u5x5 h.g37.c6901 (neg2 b64) b4 b77 b39 b91

theorem d12746 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 33 ∨ ¬ v 68 ∨ v 82 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 64 ∨ v 43 ∨ v 70 ∨ ¬ v 55 ∨ v 34 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b84 : v 84 := u4x2 (d11600 v h) b77 (neg2 b64) b43
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b91 : ¬ v 91 := u5x4 h.g47.c8303 (neg2 b55) b42 b75 (neg2 b84)
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b27 : v 27 := u5x1 h.g43.c7779 (neg2 b53) b34 b82 b48
  have b22 : v 22 := u5x1 h.g28.c4656 (neg2 b53) b75 b82 b43
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d12747 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 90 ∨ v 40 ∨ ¬ v 6 ∨ v 50 ∨ ¬ v 5 ∨ v 47 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b35 : ¬ v 35 := u10x7 (d11222 v h) (neg2 b75) b90 b50 (neg2 b29) b47 (neg2 b6) b40 b42 (neg2 b5)
  exact u4x4 h.g48.c8485 (neg2 b61) b35 b42 b90

theorem d12748 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b43 : ¬ v 43 := u8x0 (d12736 v h) b47 b70 b34 b62 b42 (neg2 b29) b7
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b77 : ¬ v 77 := u8x0 (d12744 v h) b47 b70 b34 b62 b42 (neg2 b29) b7
  have b84 : v 84 := u4x2 (d11600 v h) b77 (neg2 b64) b43
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b82 : ¬ v 82 := u7x0 (d12713 v h) b77 (neg2 b6) b48 b47 b62 b7
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b75 : ¬ v 75 := u9x0 (d12747 v h) b90 b40 (neg2 b6) b50 (neg2 b5) b47 b42 (neg2 b29)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b68 : ¬ v 68 := u13x2 (d12746 v h) b75 (neg2 b33) b82 (neg2 b5) b77 (neg2 b64) b43 b70 (neg2 b55) b34 b42 (neg2 b29)
  exact u4x4 h.g25.c4273 (neg2 b76) b48 b47 b68

theorem d12749 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 6 ∨ v 35 ∨ v 43 ∨ ¬ v 63 ∨ ¬ v 33 ∨ v 91 ∨ v 77 ∨ v 68 ∨ v 48 ∨ v 34 ∨ v 62 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b53 : v 53 := u4x1 h.g16.c3123 b32 b34 b35
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7674 b34 (neg2 b83) b48
  have b28 : v 28 := u4x1 h.g14.c2829 (neg2 b84) (neg2 b53) b62
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b14 : ¬ v 14 := u4x2 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b28)
  exact u4x4 h.g9.c1542 (neg2 b84) b14 b12 b62

theorem d12750 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 77 ∨ v 40 ∨ v 68 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b49 : v 49 := u4x3 h.g47.c8307 (neg2 b55) b42 b75
  have b91 : ¬ v 91 := u4x3 h.g47.c8306 (neg2 b55) b42 b75
  have b89 : v 89 := u4x3 h.g47.c8305 (neg2 b55) b42 b75
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b84 : ¬ v 84 := u14x0 (d12749 v h) (neg2 b6) b35 b43 (neg2 b63) (neg2 b33) b91 b77 b68 b48 b34 b62 (neg2 b29) b7
  have b64 : ¬ v 64 := u4x0 (d11589 v h) (neg2 b85) b84 b77
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b82 : v 82 := u4x3 (d11721 v h) b75 (neg2 b50) b43
  have b5 : v 5 := u5x1 h.g6.c831 (neg2 b82) (neg2 b50) b62 b7
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u5x5 h.g14.c2851 (neg2 b85) b22 b56 b27 b70

theorem d12751 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 33 ∨ ¬ v 61 ∨ v 40 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b35 : v 35 := u4x1 h.g48.c8485 (neg2 b61) b42 b90
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b54 : v 54 := u5x2 h.g24.c4122 (neg2 b71) b43 b48 b49
  have b82 : v 82 := u4x1 (d11698 v h) (neg2 b50) (neg2 b71) b43
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b63 : ¬ v 63 := u4x0 h.g30.c4935 b43 (neg2 b71) b83
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  have b30 : v 30 := u4x1 h.g32.c5536 (neg2 b61) b83 b90
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b88 : ¬ v 88 := u5x0 h.g22.c3916 b39 b40 b63 b70
  have b23 : v 23 := u4x0 h.g31.c5200 b74 b37 b88
  have b22 : v 22 := u5x1 h.g29.c4854 (neg2 b60) (neg2 b71) b83 b43
  exact u4x4 h.g2.c316 (neg2 b22) (neg2 b29) (neg2 b23) (neg2 b30)

theorem d12752 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 77 ∨ v 40 ∨ v 68 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u10x0 (d12750 v h) b77 b40 b68 b70 b34 b62 b42 (neg2 b29) b7
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b64 : v 64 := u10x0 (d12751 v h) (neg2 b33) (neg2 b61) b40 b70 b34 b62 b42 (neg2 b29) b7
  have b84 : v 84 := u4x2 (d11600 v h) b77 (neg2 b64) b43
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b63 : ¬ v 63 := u14x4 (d12749 v h) (neg2 b84) (neg2 b6) b35 b43 (neg2 b33) b91 b77 b68 b48 b34 b62 (neg2 b29) b7
  exact u4x4 h.g22.c3945 (neg2 b89) b40 b63 b42

theorem d12753 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 40 ∨ v 7 ∨ v 68 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b75 : v 75 := u10x0 (d12750 v h) b77 b40 b68 b70 b34 b62 b42 (neg2 b29) b7
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b33 : ¬ v 33 := u10x0 (d12752 v h) b77 b40 b68 b70 b34 b62 b42 (neg2 b29) b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u4x4 h.g40.c7324 (neg2 b61) b33 b40 b90

theorem d12754 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 68 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b77 : v 77 := u9x0 (d12753 v h) b40 b7 b68 b70 b34 b62 b42 (neg2 b29)
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b61 : v 61 := u4x3 h.g21.c3801 (neg2 b77) b42 (neg2 b55)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b90 : v 90 := u5x2 (d9045 v h) b42 b35 (neg2 b77) (neg2 b55)
  have b54 : ¬ v 54 := u5x2 h.g18.c3480 (neg2 b90) b34 (neg2 b61) b35
  have b56 : v 56 := u5x2 h.g18.c3469 (neg2 b90) b34 (neg2 b61) b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  exact u4x4 h.g30.c4926 (neg2 b63) b43 b76 b83

theorem d12755 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 75 ∨ v 77 ∨ v 43 ∨ v 33 ∨ ¬ v 40 ∨ v 68 ∨ ¬ v 41 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  have b69 : v 69 := u5x2 (d10977 v h) b34 (neg2 b61) b33 b70
  have b83 : v 83 := u5x3 h.g40.c7309 (neg2 b61) b33 (neg2 b75) b90
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b71 : ¬ v 71 := u5x0 h.g24.c4120 b43 b54 b48 b68
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b84 : ¬ v 84 := u4x0 h.g7.c894 b7 b5 b62
  exact u7x7 (d12716 v h) b77 (neg2 b13) b91 (neg2 b69) b57 (neg2 b85) b84

theorem d12756 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b40 : v 40 := u8x0 (d12754 v h) b68 b70 b34 b62 b42 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b61 : ¬ v 61 := u13x0 (d12755 v h) (neg2 b75) b77 b43 b33 (neg2 b40) b68 (neg2 b41) b70 b34 b62 b42 b7
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b50 : ¬ v 50 := u4x0 (d11662 v h) b6 (neg2 b85) b70
  have b64 : ¬ v 64 := u4x0 (d11591 v h) (neg2 b78) b77 (neg2 b85)
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d12757 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 5 ∨ ¬ v 68 ∨ ¬ v 47 ∨ ¬ v 41 ∨ v 48 ∨ v 34 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b82 : ¬ v 82 := u4x0 h.g17.c3275 b33 b34 (neg2 b68)
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  exact u4x4 h.g44.c7860 (neg2 b56) b48 b34 b82

theorem d12758 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 40 ∨ v 70 ∨ ¬ v 55 ∨ v 34 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  exact u4x4 h.g47.c8305 (neg2 b55) b42 b75 b89

theorem d12759 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 75 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : v 68 := u7x0 (d12756 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b40 : ¬ v 40 := u10x0 (d12757 v h) (neg2 b5) (neg2 b68) (neg2 b47) (neg2 b41) b48 b34 b42 (neg2 b29) b7
  have b33 : v 33 := u6x0 (d12758 v h) b40 b70 (neg2 b55) b34 b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 h.g30.c4925 (neg2 b63) b43 b83 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b77 : ¬ v 77 := u5x3 (d9045 v h) b42 b35 b90 (neg2 b55)
  have b57 : ¬ v 57 := u5x0 h.g48.c8377 b7 b35 b42 b90
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b82 : v 82 := u13x3 (d12746 v h) b75 (neg2 b33) (neg2 b68) (neg2 b5) b77 (neg2 b64) b43 b70 (neg2 b55) b34 b42 (neg2 b29)
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  exact u4x4 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b21) (neg2 b49)

theorem d12760 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 82 ∨ ¬ v 90 ∨ ¬ v 6 ∨ v 91 ∨ ¬ v 64 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 68 ∨ v 70 ∨ v 34 ∨ v 62 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b53 : v 53 := u4x1 h.g16.c3122 b32 b34 (neg2 b68)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  exact u4x4 h.g15.c2995 (neg2 b90) b27 (neg2 b53) b70

theorem d12761 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : v 68 := u7x0 (d12756 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b40 : ¬ v 40 := u10x0 (d12757 v h) (neg2 b5) (neg2 b68) (neg2 b47) (neg2 b41) b48 b34 b42 (neg2 b29) b7
  have b33 : v 33 := u6x0 (d12758 v h) b40 b70 (neg2 b55) b34 b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 h.g30.c4925 (neg2 b63) b43 b83 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b90 : v 90 := u8x0 (d12759 v h) b75 b70 b34 b62 b42 (neg2 b29) b7
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b77 : v 77 := u14x0 (d12760 v h) (neg2 b82) (neg2 b90) (neg2 b6) b91 (neg2 b64) (neg2 b33) b40 (neg2 b5) (neg2 b68) b70 b34 b62 (neg2 b29)
  have b61 : v 61 := u4x3 h.g21.c3801 (neg2 b77) b42 (neg2 b55)
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b21 : v 21 := u7x0 (d11144 v h) b50 (neg2 b76) b57 b54 (neg2 b41) (neg2 b36)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b69 : v 69 := u4x3 h.g11.c2134 (neg2 b82) b19 b62
  have b59 : ¬ v 59 := u4x2 h.g12.c2326 (neg2 b89) b19 b70
  have b31 : v 31 := u16x0 (d12739 v h) (neg2 b90) b35 (neg2 b69) (neg2 b6) (neg2 b5) b83 b75 (neg2 b68) (neg2 b63) b40 (neg2 b61) (neg2 b89) b91 (neg2 b55) (neg2 b29)
  have b38 : v 38 := u4x0 h.g19.c3594 b40 b59 b42
  exact u4x4 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31) (neg2 b38)

theorem d12762 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b41 : v 41 := u6x0 (d10540 v h) (neg2 b55) b34 (neg2 b36) (neg2 b29) b70
  have b47 : v 47 := u7x0 (d12748 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b68 : v 68 := u7x0 (d12756 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b40 : ¬ v 40 := u10x0 (d12757 v h) (neg2 b5) (neg2 b68) (neg2 b47) (neg2 b41) b48 b34 b42 (neg2 b29) b7
  have b33 : v 33 := u6x0 (d12758 v h) b40 b70 (neg2 b55) b34 b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b6 : v 6 := u8x0 (d11138 v h) b40 b34 b43 b35 b42 b7 b70
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 h.g30.c4925 (neg2 b63) b43 b83 (neg2 b85)
  have b75 : v 75 := u7x0 (d12761 v h) b70 b34 b62 b42 (neg2 b29) b7
  have b12 : v 12 := u4x0 h.g38.c7127 (neg2 b75) b40 (neg2 b89)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  exact u4x4 h.g9.c1314 (neg2 b76) b13 b54 b14

theorem d12766 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 40 ∨ ¬ v 70 ∨ ¬ v 55 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b41 : v 41 := u4x3 h.g21.c3807 (neg2 b77) b42 (neg2 b55)
  have b89 : v 89 := u4x3 h.g47.c8314 (neg2 b55) b42 (neg2 b77)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b43 : v 43 := u4x0 h.g23.c4028 b47 (neg2 b63) (neg2 b70)
  have b48 : v 48 := u4x1 h.g25.c4274 (neg2 b76) b47 (neg2 b70)
  exact u4x4 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41) (neg2 b48)

theorem d12767 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 48 ∨ v 43 ∨ ¬ v 47 ∨ v 40 ∨ ¬ v 70 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b78 : ¬ v 78 := u4x2 (d11586 v h) (neg2 b50) b62 b7
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  have b6 : v 6 := u4x3 h.g6.c702 (neg2 b77) b7 (neg2 b50)
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d12768 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 43 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 70 ∨ ¬ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u5x0 (d12766 v h) b40 (neg2 b70) (neg2 b55) b42
  have b89 : ¬ v 89 := u9x0 (d12767 v h) (neg2 b48) b43 (neg2 b47) b40 (neg2 b70) b62 b42 b7
  have b35 : v 35 := u4x2 h.g47.c8323 (neg2 b55) b42 b89
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  exact u4x4 (d11558 v h) (neg2 b85) b56 b7 b6

theorem d12769 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 33 ∨ v 7 ∨ v 40 ∨ ¬ v 70 ∨ ¬ v 55 ∨ v 34 ∨ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : ¬ v 48 := u10x0 (d12768 v h) b43 (neg2 b33) b40 (neg2 b70) (neg2 b55) b34 b62 b42 b7
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  exact u4x4 h.g7.c885 (neg2 b84) b7 (neg2 b50) b62

theorem d12770 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 40 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b70 : v 70 := u6x0 (d12762 v h) b34 b62 b42 (neg2 b29) b7
  have b47 : v 47 := u5x0 (d12766 v h) b40 (neg2 b70) (neg2 b55) b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  exact u9x9 (d12769 v h) b43 (neg2 b33) b7 b40 (neg2 b70) (neg2 b55) b34 b62 b42

theorem d12771 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 43 ∨ ¬ v 70 ∨ v 34 ∨ v 62 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  exact u4x4 h.g7.c885 (neg2 b84) b7 (neg2 b50) b62

theorem d12772 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 33 ∨ v 40 ∨ ¬ v 70 ∨ ¬ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u5x0 (d12766 v h) b40 (neg2 b70) (neg2 b55) b42
  have b48 : v 48 := u6x0 (d12771 v h) b43 (neg2 b70) b34 b62 b7
  have b89 : ¬ v 89 := u9x0 (d12767 v h) (neg2 b48) b43 (neg2 b47) b40 (neg2 b70) b62 b42 b7
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b6 : v 6 := u4x0 h.g42.c7589 b34 b78 (neg2 b90)
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d12773 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 40 ∨ ¬ v 55 ∨ v 34 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u4x0 h.g22.c3951 b40 b41 b42
  exact u4x4 h.g44.c7837 (neg2 b55) b41 b34 b89

theorem d12775 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 78 ∨ v 85 ∨ ¬ v 6 ∨ v 89 ∨ ¬ v 41 ∨ ¬ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d12776 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 77 ∨ ¬ v 43 ∨ ¬ v 70 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g38.c7065 (neg2 b70) b46 b77 b39

theorem d12777 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : v 70 := u6x0 (d12762 v h) b34 b62 b42 (neg2 b29) b7
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b33 : ¬ v 33 := u7x0 (d12770 v h) b40 b34 b62 b42 (neg2 b29) b7
  have b43 : v 43 := u9x0 (d12772 v h) b33 b40 (neg2 b70) (neg2 b55) b34 b62 b42 b7
  have b41 : v 41 := u5x0 (d12773 v h) b40 (neg2 b55) b34 b42
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b35 : v 35 := u4x1 h.g17.c3324 (neg2 b84) b33 b62
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b89 : ¬ v 89 := u5x4 h.g40.c7316 (neg2 b61) b33 (neg2 b75) b40
  have b32 : ¬ v 32 := u5x0 (d12776 v h) b77 (neg2 b43) (neg2 b70) (neg2 b29)
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  have b46 : v 46 := u4x3 h.g36.c6834 (neg2 b61) b32 b83
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d12778 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 41 ∨ ¬ v 75 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  exact u4x4 h.g24.c4248 (neg2 b75) b47 b48 b49

theorem d12779 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 82 ∨ v 78 ∨ ¬ v 48 ∨ v 43 ∨ v 89 ∨ ¬ v 55 ∨ v 34 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : v 41 := u4x1 h.g44.c7837 (neg2 b55) b34 b89
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  have b46 : ¬ v 46 := u4x1 h.g4.c437 (neg2 b39) (neg2 b41) (neg2 b48)
  have b6 : ¬ v 6 := u7x5 (d11193 v h) (neg2 b39) (neg2 b29) (neg2 b41) b78 (neg2 b36) (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g36.c6699 b46 b32 b82
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  exact u4x4 (d11558 v h) (neg2 b85) b56 b7 b6

theorem d12780 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : v 40 := u6x0 (d12777 v h) b34 b62 b42 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b70 : v 70 := u6x0 (d12762 v h) b34 b62 b42 (neg2 b29) b7
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b35 : v 35 := u4x2 h.g47.c8323 (neg2 b55) b42 b89
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b41 : v 41 := u4x1 h.g44.c7837 (neg2 b55) b34 b89
  have b43 : ¬ v 43 := u6x0 (d12778 v h) (neg2 b41) (neg2 b75) (neg2 b35) (neg2 b40) (neg2 b29)
  have b48 : v 48 := u6x0 (d12771 v h) b43 (neg2 b70) b34 b62 b7
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b49 : v 49 := u4x1 h.g26.c4485 (neg2 b84) b47 b62
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b32 : v 32 := u11x0 (d12779 v h) b82 b78 (neg2 b48) b43 b89 (neg2 b55) b34 b42 (neg2 b29) b7
  have b83 : v 83 := u5x3 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b47
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b69 : v 69 := u5x4 h.g17.c3298 (neg2 b83) b34 b33 (neg2 b61)
  exact u4x4 h.g38.c7038 (neg2 b69) b39 b77 b46

theorem d12781 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 41 ∨ v 68 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 70 ∨ ¬ v 55 ∨ v 34 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u6x0 (d12771 v h) b43 (neg2 b70) b34 b62 b7
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b78 : ¬ v 78 := u5x0 h.g25.c4322 b43 b47 b62 (neg2 b70)
  have b49 : v 49 := u4x1 h.g26.c4485 (neg2 b84) b47 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b91 : ¬ v 91 := u4x0 h.g22.c3990 b42 (neg2 b55) b63
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b85 : v 85 := u6x0 (d11167 v h) b6 b43 b34 b42 b7
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b76 : v 76 := u5x2 h.g48.c8356 (neg2 b57) b7 (neg2 b84) b90
  have b75 : v 75 := u5x2 h.g28.c4736 (neg2 b56) b43 b82 (neg2 b85)
  have b61 : v 61 := u5x3 h.g24.c4232 (neg2 b75) b47 (neg2 b56) (neg2 b70)
  have b83 : v 83 := u5x3 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b47
  have b64 : ¬ v 64 := u5x0 h.g44.c7879 b6 (neg2 b76) (neg2 b83) b91
  have b26 : ¬ v 26 := u6x0 (d11040 v h) (neg2 b41) b64 (neg2 b40) b50 (neg2 b36)
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b27 : v 27 := u4x1 h.g13.c2626 (neg2 b76) b26 b68
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d12782 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : v 40 := u6x0 (d12777 v h) b34 b62 b42 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : v 89 := u6x0 (d12780 v h) b34 b62 b42 (neg2 b29) b7
  have b35 : v 35 := u4x3 h.g18.c3465 (neg2 b89) b33 b34
  have b68 : ¬ v 68 := u4x3 h.g18.c3464 (neg2 b89) b33 b34
  have b70 : v 70 := u6x0 (d12762 v h) b34 b62 b42 (neg2 b29) b7
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b43 : v 43 := u11x0 (d12781 v h) (neg2 b41) b68 b33 (neg2 b40) (neg2 b70) (neg2 b55) b34 b62 b42 b7
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b48 : ¬ v 48 := u4x3 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41)
  exact u4x4 (d10375 v h) b47 b49 b48 (neg2 b70)

theorem d12783 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 62 ∨ v 7 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b55 : v 55 := u6x0 (d12730 v h) b34 b62 b42 (neg2 b29) b7
  have b40 : v 40 := u6x0 (d12777 v h) b34 b62 b42 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : v 89 := u6x0 (d12780 v h) b34 b62 b42 (neg2 b29) b7
  have b41 : ¬ v 41 := u6x0 (d12782 v h) b34 b62 b42 (neg2 b29) b7
  have b91 : ¬ v 91 := u4x0 h.g22.c3996 b42 (neg2 b55) b41
  have b77 : ¬ v 77 := u4x0 h.g21.c3807 b42 (neg2 b55) b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b37 : v 37 := u4x0 h.g19.c3564 (neg2 b55) b41 b42
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b80 : ¬ v 80 := u5x0 h.g16.c3220 b31 b33 b34 b69
  have b65 : v 65 := u4x3 h.g15.c3085 b30 b33 b34
  have b79 : ¬ v 79 := u5x0 h.g16.c3187 b30 b33 b62 b69
  have b20 : v 20 := u5x1 h.g44.c7927 (neg2 b66) b77 b41 b91
  have b19 : v 19 := u4x0 h.g39.c7157 b33 b80 (neg2 b89)
  have b13 : v 13 := u5x1 h.g44.c7918 (neg2 b65) b34 b41 b91
  have b12 : v 12 := u4x0 h.g38.c7130 b33 b79 (neg2 b89)
  exact u4x4 h.g1.c145 (neg2 b12) (neg2 b19) (neg2 b13) (neg2 b20)

theorem d12784 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 79 ∨ v 80 ∨ v 32 ∨ v 30 ∨ ¬ v 39 ∨ ¬ v 37 ∨ v 33 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b19 : v 19 := u4x0 h.g39.c7157 b33 b80 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7130 b33 b79 (neg2 b89)
  have b16 : ¬ v 16 := u4x0 h.g2.c282 (neg2 b37) (neg2 b19) (neg2 b40)
  have b11 : ¬ v 11 := u4x0 h.g1.c205 (neg2 b39) (neg2 b12) (neg2 b40)
  have b86 : ¬ v 86 := u4x3 h.g31.c5186 b16 b30 b80
  exact u4x4 h.g35.c6481 b11 b32 b79 b86

theorem d12785 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 79 ∨ v 32 ∨ v 31 ∨ ¬ v 39 ∨ ¬ v 38 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u4x0 h.g1.c205 (neg2 b39) (neg2 b12) (neg2 b40)
  have b10 : ¬ v 10 := u4x0 h.g1.c202 (neg2 b38) (neg2 b12) (neg2 b40)
  have b46 : v 46 := u4x3 h.g35.c6483 b11 b32 b79
  have b45 : v 45 := u4x3 h.g33.c5835 b10 b31 b79
  exact u4x4 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39) (neg2 b46)

theorem d12786 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 48 ∨ ¬ v 40 ∨ v 41 ∨ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b76 : ¬ v 76 := u4x0 h.g21.c3780 b41 (neg2 b55) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3996 b42 (neg2 b55) b41
  have b77 : ¬ v 77 := u4x0 h.g21.c3807 b42 (neg2 b55) b41
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b37 : v 37 := u4x0 h.g19.c3564 (neg2 b55) b41 b42
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b70 : ¬ v 70 := u5x0 h.g45.c8035 b48 b77 b41 b91
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b80 : ¬ v 80 := u5x0 h.g16.c3214 b31 b33 b62 b69
  have b79 : ¬ v 79 := u5x0 h.g16.c3187 b30 b33 b62 b69
  have b12 : ¬ v 12 := u7x0 (d12785 v h) b79 b32 b31 (neg2 b39) (neg2 b38) (neg2 b40)
  have b47 : v 47 := u4x3 h.g38.c7131 b12 b33 b79
  have b86 : v 86 := u4x3 h.g38.c7120 b12 (neg2 b75) b79
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b63 : v 63 := u5x3 h.g18.c3376 (neg2 b86) b30 b33 b70
  have b16 : v 16 := u4x0 h.g31.c5186 b30 b80 (neg2 b86)
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  have b4 : v 4 := u4x0 h.g35.c6456 b32 b78 b46
  have b18 : v 18 := u4x0 h.g35.c6510 b32 b80 b46
  have b2 : v 2 := u4x0 h.g31.c5160 b30 b78 b44
  exact u4x4 h.g0.c29 (neg2 b2) (neg2 b16) (neg2 b4) (neg2 b18)

theorem d12790 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 51 ∨ ¬ v 30 ∨ v 12 ∨ v 82 ∨ v 69 ∨ v 55 ∨ v 48 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b2 : v 2 := u5x1 h.g6.c741 (neg2 b79) b55 b62 b7
  have b44 : v 44 := u5x1 h.g25.c4336 (neg2 b79) b55 b48 b69
  have b9 : v 9 := u5x1 h.g9.c1405 (neg2 b79) b12 b62 b69
  have b6 : ¬ v 6 := u4x2 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c400 (neg2 b29) (neg2 b30) (neg2 b44)
  have b8 : ¬ v 8 := u4x0 h.g1.c169 (neg2 b29) (neg2 b9) (neg2 b30)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  exact u5x5 h.g28.c4611 (neg2 b51) b8 (neg2 b71) b82 b43

theorem d12791 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 12 ∨ v 69 ∨ ¬ v 40 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b34 : v 34 := u5x0 (d12783 v h) b62 b7 b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b55 : ¬ v 55 := u7x0 (d12786 v h) b48 (neg2 b40) b41 b62 b42 (neg2 b29)
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b51 : v 51 := u4x1 h.g19.c3555 b37 b41 b42
  have b79 : ¬ v 79 := u12x0 (d12790 v h) (neg2 b51) (neg2 b30) b12 b82 b69 b55 b48 (neg2 b34) b62 (neg2 b29) b7
  have b47 : v 47 := u4x3 h.g38.c7131 b12 b33 b79
  have b86 : v 86 := u4x3 h.g38.c7129 b12 b33 b79
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b56 : v 56 := u5x2 h.g22.c3852 (neg2 b86) b37 b41 b42
  have b71 : ¬ v 71 := u4x2 h.g28.c4746 (neg2 b56) b43 b82
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b2 : v 2 := u4x0 h.g31.c5141 b71 b78 (neg2 b86)
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b6) (neg2 b34)

theorem d12792 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 69 ∨ ¬ v 40 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b34 : v 34 := u5x0 (d12783 v h) b62 b7 b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b55 : ¬ v 55 := u7x0 (d12786 v h) b48 (neg2 b40) b41 b62 b42 (neg2 b29)
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b30 : ¬ v 30 := u8x0 (d12791 v h) b12 b69 (neg2 b40) b62 b42 (neg2 b29) b7
  have b79 : ¬ v 79 := u5x0 h.g16.c3169 b30 b55 b62 b69
  have b47 : v 47 := u4x3 h.g38.c7131 b12 b33 b79
  have b89 : ¬ v 89 := u4x3 h.g38.c7130 b12 b33 b79
  have b86 : v 86 := u4x3 h.g38.c7129 b12 b33 b79
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b54 : ¬ v 54 := u4x0 h.g32.c5347 b30 b82 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  exact u5x5 h.g18.c3376 (neg2 b86) b30 b33 b63 b70

theorem d12794 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 68 ∨ ¬ v 72 ∨ v 43 ∨ v 84 ∨ v 48 ∨ ¬ v 40 ∨ v 41 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b37 : v 37 := u5x1 h.g20.c3663 (neg2 b72) b54 b41 b42
  have b44 : v 44 := u5x1 h.g24.c4147 (neg2 b72) b54 b48 b68
  have b64 : ¬ v 64 := u4x1 (d11600 v h) b77 b84 b43
  have b47 : ¬ v 47 := u4x3 h.g4.c429 (neg2 b37) (neg2 b44) (neg2 b40)
  exact u4x4 h.g23.c4030 b43 b47 b48 b64

theorem d12795 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 79 ∨ v 30 ∨ ¬ v 12 ∨ v 82 ∨ v 83 ∨ v 78 ∨ v 84 ∨ v 33 ∨ v 48 ∨ ¬ v 40 ∨ v 41 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b71 : ¬ v 71 := u4x1 h.g27.c4503 b8 b79 b43
  have b72 : v 72 := u4x1 h.g26.c4494 b8 b79 b43
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b91 : ¬ v 91 := u4x3 h.g45.c8063 b7 b71 b42
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b54 : v 54 := u9x0 (d12794 v h) b68 (neg2 b72) b43 b84 b48 (neg2 b40) b41 b42
  have b89 : v 89 := u4x3 h.g32.c5347 (neg2 b54) b30 b82
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b76 : ¬ v 76 := u4x1 h.g42.c7614 b13 b41 b48
  have b57 : ¬ v 57 := u4x0 (d11639 v h) b76 b83 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b70 : v 70 := u4x3 h.g18.c3457 (neg2 b89) b33 b63
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d12796 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 12 ∨ v 69 ∨ v 55 ∨ v 33 ∨ v 48 ∨ ¬ v 40 ∨ v 41 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b79 : ¬ v 79 := u5x0 h.g16.c3169 b30 b55 b62 b69
  have b43 : v 43 := u14x0 (d12795 v h) b79 b30 (neg2 b12) b82 b83 b78 b84 b33 b48 (neg2 b40) b41 b42 b7
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b86 : ¬ v 86 := u5x0 h.g18.c3376 b30 b33 b63 b70
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b71 : ¬ v 71 := u4x1 h.g27.c4501 b8 b79 b86
  exact u4x4 h.g45.c8062 b7 b71 b42 b85

theorem d12797 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 51 ∨ v 8 ∨ v 82 ∨ v 83 ∨ v 84 ∨ v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : v 89 := u5x4 h.g27.c4600 (neg2 b51) b8 b75 b82
  exact u4x4 h.g18.c3457 (neg2 b89) b33 b63 b70

theorem d12798 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 43 ∨ ¬ v 47 ∨ ¬ v 51 ∨ ¬ v 30 ∨ v 8 ∨ ¬ v 12 ∨ v 78 ∨ v 48 ∨ ¬ v 34 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u4x1 h.g27.c4503 b8 b79 b43
  have b72 : v 72 := u4x1 h.g26.c4494 b8 b79 b43
  have b49 : v 49 := u4x3 h.g45.c8064 b7 b71 b42
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b13 : v 13 := u5x3 h.g9.c1566 (neg2 b85) b8 (neg2 b51) b14
  have b57 : v 57 := u4x2 h.g8.c1101 b8 (neg2 b51) b14
  have b5 : v 5 := u5x2 h.g5.c573 (neg2 b72) b2 (neg2 b57) b7
  exact u4x4 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6) (neg2 b13)

theorem d12799 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 40 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u5x0 (d12783 v h) b62 b7 b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b55 : ¬ v 55 := u7x0 (d12786 v h) b48 (neg2 b40) b41 b62 b42 (neg2 b29)
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b12 : v 12 := u7x0 (d12792 v h) b69 (neg2 b40) b62 b42 (neg2 b29) b7
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b30 : v 30 := u11x0 (d12796 v h) (neg2 b12) b69 b55 b33 b48 (neg2 b40) b41 b62 b42 b7
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b51 : v 51 := u4x1 h.g19.c3555 b37 b41 b42
  have b47 : v 47 := u8x0 (d12797 v h) (neg2 b51) b8 b82 b83 b84 b33 b48
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b79 : v 79 := u12x0 (d12798 v h) b43 (neg2 b47) (neg2 b51) (neg2 b30) b8 (neg2 b12) b78 b48 (neg2 b34) b42 b7
  have b71 : ¬ v 71 := u5x2 h.g28.c4611 (neg2 b51) b8 b82 b43
  have b2 : v 2 := u5x1 h.g6.c741 (neg2 b79) b55 b62 b7
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  exact u4x4 h.g0.c73 (neg2 b2) (neg2 b30) (neg2 b6) (neg2 b34)

theorem d12800 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 82 ∨ ¬ v 12 ∨ v 8 ∨ v 43 ∨ v 68 ∨ ¬ v 85 ∨ ¬ v 49 ∨ v 76 ∨ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : ¬ v 63 := u5x0 h.g30.c4925 b43 b76 b83 (neg2 b85)
  have b57 : ¬ v 57 := u4x0 (d11642 v h) b76 b83 (neg2 b85)
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  have b56 : v 56 := u4x0 (d11549 v h) b63 (neg2 b85) b7
  have b14 : v 14 := u4x3 h.g8.c1092 b8 b50 b57
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b47 : v 47 := u5x1 h.g24.c4237 (neg2 b75) (neg2 b56) b48 b68
  exact u4x4 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b14) (neg2 b49)

theorem d12801 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ ¬ v 83 ∨ ¬ v 12 ∨ v 8 ∨ ¬ v 77 ∨ v 78 ∨ v 55 ∨ v 33 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u4x1 h.g7.c855 (neg2 b83) b55 b7
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b13 : v 13 := u4x1 h.g9.c1503 (neg2 b83) b55 b14
  have b5 : ¬ v 5 := u4x0 h.g0.c19 (neg2 b12) (neg2 b6) (neg2 b13)
  have b57 : ¬ v 57 := u4x0 (d11651 v h) b5 b7 (neg2 b85)
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b50 : v 50 := u4x1 h.g8.c1092 b8 b57 b14
  exact u5x5 h.g47.c8179 (neg2 b50) b7 (neg2 b77) b42 b89

theorem d12802 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 12 ∨ v 8 ∨ v 43 ∨ v 68 ∨ ¬ v 77 ∨ v 76 ∨ v 78 ∨ v 55 ∨ v 33 ∨ v 48 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b83 : v 83 := u11x0 (d12800 v h) b82 (neg2 b12) b8 b43 b68 (neg2 b85) (neg2 b49) b76 b48 b7
  have b6 : v 6 := u4x1 h.g7.c855 (neg2 b83) b55 b7
  have b70 : ¬ v 70 := u4x3 h.g26.c4445 (neg2 b83) b48 b55
  have b14 : v 14 := u10x0 (d12801 v h) (neg2 b83) (neg2 b12) b8 (neg2 b77) b78 b55 b33 b42 b7
  have b47 : ¬ v 47 := u4x1 h.g2.c230 (neg2 b12) (neg2 b14) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b5 : v 5 := u4x0 h.g38.c7104 b33 b78 b47
  have b56 : ¬ v 56 := u4x0 h.g28.c4737 b43 b75 b82
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  exact u5x5 h.g9.c1555 (neg2 b85) b8 b56 b13 b70

theorem d12803 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 5 ∨ ¬ v 12 ∨ v 8 ∨ v 68 ∨ ¬ v 77 ∨ v 78 ∨ v 55 ∨ v 33 ∨ v 48 ∨ v 41 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b6 : v 6 := u4x1 h.g7.c855 (neg2 b83) b55 b7
  have b70 : ¬ v 70 := u4x3 h.g26.c4445 (neg2 b83) b48 b55
  have b14 : v 14 := u10x0 (d12801 v h) (neg2 b83) (neg2 b12) b8 (neg2 b77) b78 b55 b33 b42 b7
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b47 : ¬ v 47 := u4x1 h.g2.c230 (neg2 b12) (neg2 b14) (neg2 b49)
  have b56 : v 56 := u5x2 h.g9.c1555 (neg2 b85) b8 b13 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  exact u4x4 h.g44.c7848 (neg2 b56) b48 b75 b41

theorem d12804 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 8 ∨ v 43 ∨ ¬ v 77 ∨ v 76 ∨ ¬ v 54 ∨ v 55 ∨ v 33 ∨ v 48 ∨ v 41 ∨ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b82 : v 82 := u13x0 (d12802 v h) (neg2 b12) b8 b43 b68 (neg2 b77) b76 b78 b55 b33 b48 b42 b7
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b35 : v 35 := u4x3 h.g17.c3270 (neg2 b82) b33 b62
  have b83 : ¬ v 83 := u13x0 (d12803 v h) (neg2 b5) (neg2 b12) b8 b68 (neg2 b77) b78 b55 b33 b48 b41 b42 b7
  have b63 : ¬ v 63 := u5x0 h.g30.c4925 b43 b76 b83 (neg2 b85)
  have b57 : ¬ v 57 := u4x0 (d11642 v h) b76 b83 (neg2 b85)
  have b58 : ¬ v 58 := u5x0 h.g29.c4791 b8 b76 b83 b43
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  have b56 : v 56 := u4x0 (d11549 v h) b63 (neg2 b85) b7
  have b65 : ¬ v 65 := u4x3 h.g8.c1091 b8 b50 b57
  have b30 : v 30 := u4x0 h.g15.c3070 (neg2 b54) b58 b65
  have b44 : v 44 := u4x0 h.g23.c4048 (neg2 b56) b48 b65
  exact u4x4 h.g3.c410 (neg2 b30) (neg2 b44) (neg2 b35) (neg2 b49)

theorem d12806 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 65 ∨ v 12 ∨ v 8 ∨ v 43 ∨ v 91 ∨ ¬ v 85 ∨ ¬ v 54 ∨ ¬ v 69 ∨ v 55 ∨ v 48 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b58 : ¬ v 58 := u5x3 h.g9.c1570 (neg2 b85) b8 b12 b70
  have b71 : ¬ v 71 := u4x0 (d11702 v h) (neg2 b64) b84 b91
  have b30 : v 30 := u4x0 h.g15.c3070 (neg2 b54) b58 b65
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b72 : ¬ v 72 := u4x2 h.g32.c5749 (neg2 b69) b37 b91
  have b86 : ¬ v 86 := u4x3 h.g31.c5141 b2 b71 b78
  have b79 : ¬ v 79 := u5x0 h.g6.c741 b2 b55 b62 b7
  exact u4x4 h.g26.c4492 b8 b72 b79 b86

theorem d12807 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 43 ∨ ¬ v 77 ∨ v 76 ∨ v 55 ∨ v 33 ∨ v 48 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b89 : v 89 := u5x4 h.g47.c8179 (neg2 b50) b7 (neg2 b77) b42
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b83 : v 83 := u5x3 h.g30.c4925 (neg2 b63) b43 b76 (neg2 b85)
  have b70 : v 70 := u4x3 h.g18.c3460 (neg2 b89) b33 (neg2 b61)
  exact u4x4 h.g26.c4445 (neg2 b83) b48 b55 (neg2 b70)

theorem d12808 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 43 ∨ ¬ v 40 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u5x0 (d12783 v h) b62 b7 b42 (neg2 b29)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b55 : ¬ v 55 := u7x0 (d12786 v h) b48 (neg2 b40) b41 b62 b42 (neg2 b29)
  have b69 : v 69 := u6x0 (d12799 v h) (neg2 b40) b62 b42 (neg2 b29) b7
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b50 : ¬ v 50 := u9x0 (d12807 v h) b43 (neg2 b77) b76 b55 b33 b48 b42 b7
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b12 : ¬ v 12 := u13x0 (d12804 v h) b8 b43 (neg2 b77) b76 (neg2 b54) b55 b33 b48 b41 b62 b42 b7
  have b65 : ¬ v 65 := u5x0 h.g41.c7426 b12 b33 b84 b91
  exact u15x15 (d12806 v h) b50 b65 b12 b8 b43 b91 (neg2 b85) (neg2 b54) (neg2 b69) b55 b48 (neg2 b34) b62 (neg2 b29) b7

theorem d12809 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ v 91 ∨ ¬ v 69 ∨ v 84 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b12 : ¬ v 12 := u4x2 h.g1.c193 (neg2 b8) (neg2 b36) (neg2 b40)
  have b13 : ¬ v 13 := u4x2 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b34)
  have b72 : v 72 := u4x1 h.g42.c7605 b13 b41 b48
  have b9 : v 9 := u5x1 h.g9.c1222 (neg2 b72) b12 b13 b68
  have b37 : v 37 := u5x1 h.g32.c5743 (neg2 b69) (neg2 b72) b84 b91
  exact u4x4 h.g1.c190 (neg2 b8) (neg2 b36) (neg2 b9) (neg2 b37)

theorem d12810 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u5x0 (d12783 v h) b62 b7 b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b55 : ¬ v 55 := u7x0 (d12786 v h) b48 (neg2 b40) b41 b62 b42 (neg2 b29)
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b69 : v 69 := u6x0 (d12799 v h) (neg2 b40) b62 b42 (neg2 b29) b7
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b49 : v 49 := u4x3 h.g46.c8073 b7 (neg2 b77) b42
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b8 : ¬ v 8 := u7x0 (d12809 v h) b91 (neg2 b69) b84 (neg2 b40) (neg2 b34) (neg2 b29)
  have b43 : v 43 := u7x1 (d12808 v h) b8 (neg2 b40) b62 b42 (neg2 b29) b7
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b5 : v 5 := u4x0 h.g38.c7104 b33 b78 b47
  have b83 : v 83 := u7x3 (d11076 v h) b33 (neg2 b77) b35 b42 b47 b70
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b61 : ¬ v 61 := u5x3 h.g18.c3453 (neg2 b89) b33 (neg2 b54) b35
  have b51 : ¬ v 51 := u5x0 h.g27.c4601 b8 b75 b82 (neg2 b85)
  have b6 : v 6 := u4x1 h.g7.c855 (neg2 b83) b55 b7
  have b12 : ¬ v 12 := u13x2 (d12803 v h) (neg2 b83) (neg2 b5) b8 b68 (neg2 b77) b78 b55 b33 b48 b41 b42 b7
  have b58 : ¬ v 58 := u4x2 h.g10.c1678 (neg2 b89) b12 b70
  have b65 : ¬ v 65 := u5x0 h.g41.c7427 b12 b33 b84 (neg2 b89)
  have b71 : ¬ v 71 := u5x0 h.g9.c1189 b8 b12 b61 b68
  have b30 : v 30 := u4x0 h.g15.c3061 b51 b58 b65
  exact u7x7 (d12339 v h) (neg2 b30) (neg2 b34) (neg2 b43) b71 (neg2 b29) (neg2 b6) b78

theorem d12811 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 42 ∨ v 7 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u5x0 (d12783 v h) b62 b7 b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b40 : ¬ v 40 := u5x0 (d12810 v h) b62 b42 (neg2 b29) b7
  have b91 : ¬ v 91 := u4x0 h.g22.c4005 b42 b40 b41
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b89 : ¬ v 89 := u4x0 h.g22.c3951 b40 b41 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b38 : v 38 := u4x0 h.g20.c3600 b40 b41 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3978 b41 b40 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b50 : ¬ v 50 := u5x0 h.g46.c8170 b7 b75 b42 b89
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b84 : ¬ v 84 := u5x0 h.g7.c874 b7 b55 b62 b69
  have b80 : ¬ v 80 := u5x0 h.g16.c3196 b31 b55 b62 b69
  have b64 : ¬ v 64 := u4x1 (d11605 v h) b91 b77 b84
  have b43 : v 43 := u4x0 h.g22.c4006 b50 b57 b64
  have b15 : v 15 := u4x0 h.g10.c1738 b50 b57 b64
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b18 : ¬ v 18 := u4x2 h.g2.c276 (neg2 b15) (neg2 b36) (neg2 b39)
  exact u4x4 h.g35.c6510 b18 b32 b80 b46

theorem d12812 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 40 ∨ ¬ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b76 : ¬ v 76 := u5x0 h.g21.c3786 b41 b40 (neg2 b62) b42
  have b90 : ¬ v 90 := u5x0 h.g22.c3975 b41 b40 (neg2 b62) b42
  exact u4x4 h.g48.c8494 (neg2 b62) b42 b76 b90

theorem d12813 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 79 ∨ v 80 ∨ v 34 ∨ ¬ v 41 ∨ v 32 ∨ v 30 ∨ ¬ v 39 ∨ ¬ v 37 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b20 : v 20 := u4x0 h.g42.c7643 b34 b80 (neg2 b90)
  have b13 : v 13 := u4x0 h.g42.c7616 b34 b79 (neg2 b90)
  have b16 : ¬ v 16 := u4x0 h.g2.c283 (neg2 b37) (neg2 b20) (neg2 b41)
  have b11 : ¬ v 11 := u4x0 h.g1.c206 (neg2 b39) (neg2 b13) (neg2 b41)
  have b86 : ¬ v 86 := u4x3 h.g31.c5186 b16 b30 b80
  exact u4x4 h.g35.c6481 b11 b32 b79 b86

theorem d12814 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 79 ∨ ¬ v 41 ∨ v 32 ∨ v 31 ∨ ¬ v 39 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b11 : ¬ v 11 := u4x0 h.g1.c206 (neg2 b39) (neg2 b13) (neg2 b41)
  have b10 : ¬ v 10 := u4x0 h.g1.c203 (neg2 b38) (neg2 b13) (neg2 b41)
  have b46 : v 46 := u4x3 h.g35.c6483 b11 b32 b79
  have b45 : v 45 := u4x3 h.g33.c5835 b10 b31 b79
  exact u4x4 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39) (neg2 b46)

theorem d12815 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b91 : ¬ v 91 := u4x0 h.g22.c4002 b42 b40 (neg2 b62)
  have b77 : ¬ v 77 := u4x0 h.g21.c3813 b42 b40 (neg2 b62)
  have b89 : ¬ v 89 := u4x0 h.g22.c3948 b40 (neg2 b62) b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b38 : v 38 := u4x0 h.g20.c3597 b40 (neg2 b62) b42
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b39 : v 39 := u4x0 h.g20.c3624 b40 (neg2 b62) b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b41 : v 41 := u4x0 (d12812 v h) b40 (neg2 b62) b42
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b79 : ¬ v 79 := u5x0 h.g16.c3175 b30 b55 b34 b69
  have b81 : ¬ v 81 := u5x0 h.g16.c3229 b32 b55 b34 b69
  have b13 : ¬ v 13 := u7x0 (d12814 v h) b79 (neg2 b41) b32 b31 (neg2 b39) (neg2 b38)
  have b48 : v 48 := u4x3 h.g42.c7617 b13 b34 b79
  have b86 : v 86 := u4x3 h.g42.c7615 b13 b34 b79
  have b45 : ¬ v 45 := u4x1 h.g4.c434 (neg2 b38) (neg2 b41) (neg2 b48)
  have b23 : v 23 := u4x0 h.g31.c5213 b30 b81 (neg2 b86)
  have b24 : v 24 := u4x0 h.g33.c5862 b31 b81 b45
  exact u4x4 h.g3.c343 (neg2 b23) (neg2 b37) (neg2 b24) (neg2 b38)

theorem d12816 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 79 ∨ v 30 ∨ v 68 ∨ v 82 ∨ v 34 ∨ ¬ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7616 b13 b34 b79
  have b86 : v 86 := u4x3 h.g42.c7615 b13 b34 b79
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b54 : ¬ v 54 := u4x0 h.g32.c5348 b30 b82 (neg2 b86)
  exact u4x4 h.g9.c1312 (neg2 b76) b13 b54 b68

theorem d12817 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 39 ∨ v 32 ∨ v 68 ∨ v 69 ∨ v 34 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b79 : ¬ v 79 := u5x0 h.g16.c3193 b30 b33 b34 b69
  have b13 : v 13 := u8x0 (d12816 v h) b79 b30 b68 b82 b34 (neg2 b62) b42
  have b12 : ¬ v 12 := u4x0 h.g1.c208 (neg2 b40) (neg2 b13) (neg2 b41)
  have b11 : ¬ v 11 := u4x0 h.g1.c206 (neg2 b39) (neg2 b13) (neg2 b41)
  have b47 : v 47 := u4x3 h.g38.c7131 b12 b33 b79
  have b46 : v 46 := u4x3 h.g35.c6483 b11 b32 b79
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d12818 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 51 ∨ ¬ v 39 ∨ v 32 ∨ v 82 ∨ v 34 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b11 : ¬ v 11 := u4x0 h.g1.c206 (neg2 b39) (neg2 b13) (neg2 b41)
  have b46 : v 46 := u5x4 h.g35.c6564 (neg2 b51) b11 b32 b82
  have b89 : v 89 := u5x4 h.g35.c6562 (neg2 b51) b11 b32 b82
  have b43 : ¬ v 43 := u4x1 h.g4.c423 (neg2 b36) (neg2 b39) (neg2 b46)
  have b47 : ¬ v 47 := u4x3 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40)
  have b48 : ¬ v 48 := u4x3 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41)
  have b70 : v 70 := u4x3 h.g18.c3463 (neg2 b89) b33 b34
  have b75 : v 75 := u5x2 h.g28.c4602 (neg2 b51) b8 b82 b43
  exact u4x4 h.g24.c4247 (neg2 b75) b47 b48 (neg2 b70)

theorem d12819 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 32 ∨ v 68 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b30 : v 30 := u11x0 (d12817 v h) (neg2 b39) b32 b68 b69 b34 (neg2 b41) b33 (neg2 b40) (neg2 b62) b42
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b51 : v 51 := u4x1 h.g19.c3552 b37 (neg2 b62) b42
  have b13 : ¬ v 13 := u9x0 (d12818 v h) (neg2 b51) (neg2 b39) b32 b82 b34 (neg2 b41) b33 (neg2 b40)
  have b90 : ¬ v 90 := u5x4 h.g43.c7724 (neg2 b51) b13 b34 b82
  have b76 : ¬ v 76 := u4x0 h.g9.c1321 b13 (neg2 b51) b68
  exact u4x4 h.g48.c8494 (neg2 b62) b42 b76 b90

theorem d12820 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 68 ∨ v 55 ∨ v 69 ∨ ¬ v 41 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b81 : ¬ v 81 := u5x0 h.g16.c3229 b32 b55 b34 b69
  have b39 : ¬ v 39 := u8x0 (d12819 v h) b32 b68 b69 (neg2 b41) (neg2 b62) b42 (neg2 b29)
  have b53 : v 53 := u4x1 h.g20.c3606 b39 (neg2 b62) b42
  have b90 : v 90 := u4x3 h.g37.c6865 (neg2 b62) b39 b32
  have b88 : ¬ v 88 := u4x3 h.g37.c6866 (neg2 b62) b39 b32
  have b27 : v 27 := u5x1 h.g43.c7778 (neg2 b53) b34 b82 (neg2 b90)
  have b26 : v 26 := u4x0 h.g39.c7183 b33 b81 b88
  exact u4x4 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b27) (neg2 b41)

theorem d12821 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 66 ∨ v 80 ∨ v 55 ∨ v 34 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b84 : v 84 := u6x1 (d12070 v h) (neg2 b90) b33 (neg2 b40) (neg2 b41) b34
  have b20 : v 20 := u4x0 h.g42.c7643 b34 b80 (neg2 b90)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  exact u4x4 h.g10.c1757 b15 b19 b57 (neg2 b66)

theorem d12822 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 55 ∨ v 69 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b80 : ¬ v 80 := u5x0 h.g16.c3202 b31 b55 b34 b69
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b32 : v 32 := u8x0 (d12820 v h) b68 b55 b69 (neg2 b41) (neg2 b62) b42 (neg2 b29)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b53 : v 53 := u4x1 h.g20.c3606 b39 (neg2 b62) b42
  have b90 : ¬ v 90 := u9x0 (d12821 v h) (neg2 b66) b80 b55 b34 (neg2 b41) b33 (neg2 b40) b7
  have b76 : v 76 := u4x2 h.g37.c6847 (neg2 b62) b39 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b38 : v 38 := u5x1 h.g34.c6211 (neg2 b62) b31 b83 b90
  have b27 : v 27 := u4x1 h.g13.c2617 (neg2 b76) (neg2 b53) b68
  have b24 : ¬ v 24 := u4x0 h.g3.c350 (neg2 b38) (neg2 b27) (neg2 b41)
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b26 : ¬ v 26 := u4x0 h.g3.c355 (neg2 b40) (neg2 b27) (neg2 b41)
  have b45 : v 45 := u5x4 h.g33.c5970 (neg2 b53) b24 b31 b82
  have b75 : ¬ v 75 := u4x0 h.g13.c2593 b26 b61 b68
  have b43 : ¬ v 43 := u4x1 h.g4.c422 (neg2 b36) (neg2 b38) (neg2 b45)
  exact u5x5 h.g28.c4656 (neg2 b53) b22 b75 b82 b43

theorem d12824 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 80 ∨ v 73 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  have b43 : v 43 := u4x3 h.g27.c4521 b15 b73 b80
  have b47 : v 47 := u4x3 h.g39.c7158 b19 b33 b80
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d12825 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 76 ∨ ¬ v 52 ∨ v 82 ∨ v 34 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u4x3 h.g11.c1969 (neg2 b76) b20 (neg2 b52)
  have b89 : v 89 := u5x4 h.g43.c7741 (neg2 b52) b20 (neg2 b76) b82
  exact u4x4 h.g18.c3464 (neg2 b89) b33 b34 (neg2 b68)

theorem d12826 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 15 ∨ v 61 ∨ ¬ v 76 ∨ ¬ v 52 ∨ v 82 ∨ v 34 ∨ ¬ v 41 ∨ ¬ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b75 : v 75 := u5x2 h.g28.c4627 (neg2 b52) b15 b82 b89
  have b6 : v 6 := u5x1 h.g5.c660 (neg2 b76) b54 b61 b7
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12827 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 31 ∨ v 69 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b20 : v 20 := u6x0 (d12825 v h) (neg2 b76) (neg2 b52) b82 b34 b33
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  have b89 : v 89 := u10x0 (d12826 v h) b15 b61 (neg2 b76) (neg2 b52) b82 b34 (neg2 b41) (neg2 b40) b7
  have b70 : v 70 := u4x3 h.g18.c3463 (neg2 b89) b33 b34
  have b68 : ¬ v 68 := u4x3 h.g18.c3464 (neg2 b89) b33 b34
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b75 : ¬ v 75 := u4x0 h.g10.c1945 b19 b61 b68
  have b43 : ¬ v 43 := u4x1 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  exact u5x5 h.g28.c4629 (neg2 b52) b15 b75 b82 b43

theorem d12828 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 69 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b31 : v 31 := u7x0 (d12822 v h) b55 b69 (neg2 b41) b42 (neg2 b29) b7
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b90 : v 90 := u7x0 (d12827 v h) (neg2 b31) b69 (neg2 b41) b42 (neg2 b29) b7
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b54 : ¬ v 54 := u4x0 h.g43.c7805 b34 b82 (neg2 b90)
  have b32 : v 32 := u8x0 (d12820 v h) b68 b55 b69 (neg2 b41) (neg2 b62) b42 (neg2 b29)
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d12829 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b55 : v 55 := u6x0 (d12828 v h) b69 (neg2 b41) b42 (neg2 b29) b7
  have b38 : v 38 := u4x0 h.g19.c3588 (neg2 b55) (neg2 b62) b42
  have b37 : v 37 := u4x0 h.g19.c3561 (neg2 b55) (neg2 b62) b42
  have b39 : v 39 := u4x0 h.g20.c3615 (neg2 b55) (neg2 b62) b42
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  exact u11x11 (d12817 v h) b30 (neg2 b39) b32 b68 b69 b34 (neg2 b41) b33 (neg2 b40) (neg2 b62) b42

theorem d12830 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 70 ∨ ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : ¬ v 43 := u4x1 h.g4.c422 (neg2 b36) (neg2 b38) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g4.c434 (neg2 b38) (neg2 b45) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b40)
  exact u4x4 h.g23.c4031 b43 b47 b48 (neg2 b70)

theorem d12831 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 32 ∨ v 30 ∨ v 91 ∨ ¬ v 39 ∨ ¬ v 37 ∨ v 77 ∨ ¬ v 66 ∨ ¬ v 38 ∨ v 34 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b45 : ¬ v 45 := u5x0 (d12830 v h) (neg2 b70) (neg2 b38) (neg2 b41) (neg2 b40)
  have b80 : ¬ v 80 := u4x3 h.g34.c6414 (neg2 b70) b45 b77
  have b20 : v 20 := u4x0 h.g42.c7643 b34 b80 (neg2 b90)
  have b79 : v 79 := u9x1 (d12813 v h) (neg2 b90) b80 b34 (neg2 b41) b32 b30 (neg2 b39) (neg2 b37)
  have b16 : ¬ v 16 := u4x0 h.g2.c283 (neg2 b37) (neg2 b20) (neg2 b41)
  exact u5x5 h.g32.c5656 (neg2 b66) b16 b77 (neg2 b79) b91

theorem d12832 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 70 ∨ v 45 ∨ v 91 ∨ v 77 ∨ ¬ v 66 ∨ v 31 ∨ ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  have b17 : ¬ v 17 := u4x0 h.g2.c287 (neg2 b38) (neg2 b20) (neg2 b41)
  have b59 : ¬ v 59 := u4x2 h.g10.c1760 b15 b19 (neg2 b66)
  have b82 : ¬ v 82 := u5x3 h.g41.c7438 (neg2 b66) b19 b77 b91
  have b52 : ¬ v 52 := u5x0 h.g33.c5943 b17 b31 b82 b45
  exact u4x4 h.g23.c4061 b45 b52 b59 (neg2 b70)

theorem d12833 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 45 ∨ ¬ v 76 ∨ v 91 ∨ v 77 ∨ ¬ v 66 ∨ v 68 ∨ v 31 ∨ ¬ v 38 ∨ v 34 ∨ ¬ v 41 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b80 : ¬ v 80 := u4x3 h.g34.c6414 (neg2 b70) b45 b77
  have b20 : ¬ v 20 := u10x0 (d12832 v h) (neg2 b70) b45 b91 b77 (neg2 b66) b31 (neg2 b38) (neg2 b41) (neg2 b40)
  have b83 : ¬ v 83 := u5x3 h.g44.c7942 (neg2 b66) b20 b34 b91
  have b48 : v 48 := u4x3 h.g42.c7644 b20 b34 b80
  have b19 : v 19 := u4x2 h.g11.c1979 (neg2 b76) b20 (neg2 b66)
  have b87 : v 87 := u4x3 h.g42.c7642 b20 b34 b80
  have b63 : ¬ v 63 := u4x0 h.g34.c6240 b45 b31 b83
  have b61 : ¬ v 61 := u4x0 h.g34.c6186 b31 b83 b45
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b36) (neg2 b19) (neg2 b40)
  have b17 : ¬ v 17 := u4x0 h.g2.c286 (neg2 b38) (neg2 b19) (neg2 b40)
  have b56 : v 56 := u5x2 h.g12.c2252 (neg2 b87) b17 b63 (neg2 b66)
  have b73 : ¬ v 73 := u5x0 h.g24.c4177 b45 (neg2 b56) b61 b68
  exact u4x4 h.g27.c4521 b15 b73 b80 b43

theorem d12834 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 76 ∨ v 90 ∨ v 32 ∨ ¬ v 55 ∨ v 68 ∨ v 34 ∨ ¬ v 41 ∨ v 33 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b47 : v 47 := u4x2 h.g25.c4273 (neg2 b76) b48 b68
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b61 : ¬ v 61 := u5x0 h.g40.c7312 b33 (neg2 b75) (neg2 b82) b90
  exact u9x9 (d9408 v h) b61 b34 (neg2 b47) (neg2 b41) (neg2 b75) (neg2 b55) b68 b42 b81

theorem d12835 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  have b77 : ¬ v 77 := u4x0 h.g21.c3804 b42 (neg2 b55) (neg2 b62)
  have b37 : v 37 := u4x0 h.g19.c3561 (neg2 b55) (neg2 b62) b42
  have b39 : v 39 := u4x0 h.g20.c3615 (neg2 b55) (neg2 b62) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3993 b42 (neg2 b55) (neg2 b62)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b90 : ¬ v 90 := u13x0 (d12831 v h) b32 b30 b91 (neg2 b39) (neg2 b37) b77 (neg2 b66) (neg2 b38) b34 (neg2 b41) b33 (neg2 b40)
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b70 : v 70 := u10x0 (d12834 v h) (neg2 b76) b90 b32 (neg2 b55) b68 b34 (neg2 b41) b33 b42
  have b45 : ¬ v 45 := u5x0 (d12830 v h) (neg2 b70) (neg2 b38) (neg2 b41) (neg2 b40)
  exact u12x12 (d12833 v h) (neg2 b70) b45 (neg2 b76) b91 b77 (neg2 b66) b68 b31 (neg2 b38) b34 (neg2 b41) (neg2 b40)

theorem d12836 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 45 ∨ v 55 ∨ ¬ v 38 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 40 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b6 : v 6 := u4x3 h.g7.c882 (neg2 b84) b7 b55
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b78 : v 78 := u4x2 h.g33.c5808 b3 b31 b45
  have b59 : v 59 := u4x2 h.g4.c489 b3 b5 b7
  have b21 : v 21 := u4x1 h.g11.c2175 (neg2 b84) b55 (neg2 b59)
  have b15 : v 15 := u5x1 h.g11.c2012 (neg2 b78) b55 (neg2 b59) (neg2 b66)
  exact u4x4 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21) (neg2 b35)

theorem d12837 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 38 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b55 : ¬ v 55 := u6x0 (d12835 v h) (neg2 b38) (neg2 b41) (neg2 b62) b42 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b35 : v 35 := u5x0 (d9367 v h) b33 b34 b42 (neg2 b62)
  have b84 : ¬ v 84 := u9x0 (d12836 v h) b45 b55 (neg2 b38) (neg2 b35) (neg2 b41) (neg2 b40) (neg2 b29) b7
  have b90 : ¬ v 90 := u6x0 (d12070 v h) b84 b33 (neg2 b40) (neg2 b41) b34
  have b70 : ¬ v 70 := u4x0 h.g34.c6429 b45 b31 b84
  have b17 : v 17 := u5x1 h.g34.c6321 (neg2 b66) b31 b84 b45
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b20 : ¬ v 20 := u4x2 h.g2.c287 (neg2 b17) (neg2 b38) (neg2 b41)
  exact u5x5 h.g44.c7932 (neg2 b66) b20 (neg2 b76) b84 b48

theorem d12838 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  have b45 : v 45 := u6x0 (d12837 v h) (neg2 b38) (neg2 b41) b42 (neg2 b29) b7
  have b48 : ¬ v 48 := u4x3 h.g4.c434 (neg2 b38) (neg2 b45) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b40)
  have b70 : ¬ v 70 := u5x1 (d12830 v h) (neg2 b45) (neg2 b38) (neg2 b41) (neg2 b40)
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u4x4 h.g48.c8494 (neg2 b62) b42 b76 b90

theorem d12839 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 45 ∨ v 38 ∨ ¬ v 69 ∨ v 34 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : v 35 := u5x0 (d9367 v h) b33 b34 b42 (neg2 b62)
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b31 : v 31 := u4x2 h.g34.c6217 (neg2 b62) b38 b90
  have b91 : v 91 := u4x3 h.g34.c6388 (neg2 b69) b38 b77
  have b43 : ¬ v 43 := u4x1 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  have b49 : ¬ v 49 := u4x3 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35)
  have b56 : v 56 := u5x2 h.g22.c3982 (neg2 b91) b42 (neg2 b62) b70
  exact u4x4 h.g23.c4023 b43 (neg2 b56) b48 b49

theorem d12840 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b69 : v 69 := u5x0 (d12829 v h) (neg2 b41) b42 (neg2 b29) b7
  have b38 : ¬ v 38 := u5x0 (d12838 v h) (neg2 b41) b42 (neg2 b29) b7
  have b70 : v 70 := u8x0 (d12839 v h) (neg2 b45) b38 (neg2 b69) b34 (neg2 b62) b42 (neg2 b29)
  have b55 : ¬ v 55 := u4x1 h.g19.c3588 b38 (neg2 b62) b42
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : v 35 := u5x0 (d9367 v h) b33 b34 b42 (neg2 b62)
  have b43 : ¬ v 43 := u4x1 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  have b49 : ¬ v 49 := u4x3 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b91 : v 91 := u4x3 h.g34.c6388 (neg2 b69) b38 b77
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b56 : v 56 := u4x2 h.g22.c3984 (neg2 b91) b42 (neg2 b62)
  exact u4x4 h.g23.c4016 b43 (neg2 b56) b57 (neg2 b70)

theorem d12841 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 38 ∨ ¬ v 69 ∨ v 34 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 62 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3588 b38 (neg2 b62) b42
  have b91 : v 91 := u4x3 h.g34.c6406 (neg2 b69) b38 b31
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b90 : v 90 := u4x3 h.g34.c6217 (neg2 b62) b38 b31
  have b76 : v 76 := u4x2 h.g48.c8495 (neg2 b62) b42 (neg2 b91)
  have b20 : v 20 := u4x1 h.g11.c1969 (neg2 b76) (neg2 b52) b68
  have b84 : v 84 := u6x1 (d12070 v h) (neg2 b90) b33 (neg2 b40) (neg2 b41) b34
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  exact u4x4 h.g10.c1748 b15 (neg2 b52) b57 (neg2 b66)

theorem d12842 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b69 : v 69 := u5x0 (d12829 v h) (neg2 b41) b42 (neg2 b29) b7
  have b38 : ¬ v 38 := u5x0 (d12838 v h) (neg2 b41) b42 (neg2 b29) b7
  have b55 : ¬ v 55 := u4x1 h.g19.c3588 b38 (neg2 b62) b42
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b31 : v 31 := u10x0 (d12841 v h) b38 (neg2 b69) b34 (neg2 b41) b33 (neg2 b40) (neg2 b62) b42 b7
  have b45 : ¬ v 45 := u6x1 (d12840 v h) (neg2 b31) (neg2 b41) b42 (neg2 b29) b7
  have b76 : v 76 := u4x2 h.g34.c6201 (neg2 b62) b38 b45
  have b77 : v 77 := u4x2 h.g34.c6390 (neg2 b69) b38 b45
  have b73 : ¬ v 73 := u4x2 h.g34.c6210 (neg2 b62) b38 b45
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b82 : v 82 := u4x2 h.g43.c7805 (neg2 b54) b34 (neg2 b90)
  have b70 : v 70 := u4x3 h.g18.c3481 (neg2 b90) b34 (neg2 b54)
  have b68 : ¬ v 68 := u4x3 h.g18.c3482 (neg2 b90) b34 (neg2 b54)
  have b47 : v 47 := u4x1 h.g42.c7566 (neg2 b70) b33 (neg2 b82)
  have b20 : v 20 := u4x1 h.g11.c1969 (neg2 b76) (neg2 b52) b68
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b80 : v 80 := u6x1 (d12824 v h) (neg2 b20) b73 (neg2 b41) b33 (neg2 b40)
  exact u5x5 h.g25.c4364 (neg2 b80) b45 b55 b48 (neg2 b70)

theorem d12844 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 40 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b48 : v 48 := u5x3 (d12514 v h) b41 (neg2 b76) (neg2 b90) b42
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  exact u3x3 (d11441 v h) (neg2 b34) (neg2 b40) (neg2 b48)

theorem d12845 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 38 ∨ v 41 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b76 : v 76 := u4x2 h.g34.c6201 (neg2 b62) b38 b45
  have b73 : ¬ v 73 := u4x2 h.g34.c6210 (neg2 b62) b38 b45
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b70 : ¬ v 70 := u4x0 h.g34.c6417 b45 b77 b38
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b34 : v 34 := u7x1 (d10552 v h) b41 (neg2 b76) b42 (neg2 b36) (neg2 b29) b70
  have b20 : v 20 := u5x1 h.g43.c7749 (neg2 b52) (neg2 b76) b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7857 b48 (neg2 b76) b41
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b87 : ¬ v 87 := u5x0 h.g22.c3874 b38 b56 (neg2 b62) b70
  exact u4x4 h.g46.c8116 b21 b73 b42 b87

theorem d12846 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 38 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b45 : v 45 := u6x0 (d12845 v h) b38 b41 (neg2 b62) b42 (neg2 b29)
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : v 35 := u4x2 h.g49.c8512 (neg2 b62) b42 b90
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b31 : v 31 := u4x2 h.g34.c6217 (neg2 b62) b38 b90
  have b73 : ¬ v 73 := u4x2 h.g34.c6208 (neg2 b62) b38 b90
  have b43 : ¬ v 43 := u4x1 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  have b49 : ¬ v 49 := u4x3 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b21 : v 21 := u4x0 h.g46.c8118 b73 b42 b49
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b82 : v 82 := u5x3 h.g28.c4638 (neg2 b52) b15 (neg2 b71) b43
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b56 : ¬ v 56 := u5x2 h.g24.c4125 (neg2 b71) b43 b61 b49
  have b68 : v 68 := u5x4 h.g10.c1828 (neg2 b71) b15 (neg2 b52) b61
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  exact u5x5 h.g41.c7492 (neg2 b68) b33 b77 (neg2 b82) b91

theorem d12847 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 77 ∨ v 38 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b90 : v 90 := u5x0 (d12846 v h) b38 b42 (neg2 b29) b7
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b87 : ¬ v 87 := u4x3 h.g34.c6200 (neg2 b62) b38 b76
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b45 : v 45 := u6x0 (d12845 v h) b38 b41 (neg2 b62) b42 (neg2 b29)
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3591 b38 b41 b42
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b20 : v 20 := u4x0 h.g42.c7631 b73 b41 (neg2 b90)
  have b21 : v 21 := u4x0 h.g46.c8116 b73 b42 b87
  have b48 : ¬ v 48 := u4x1 h.g2.c315 (neg2 b20) (neg2 b21) (neg2 b49)
  have b34 : v 34 := u4x2 h.g44.c7866 (neg2 b56) b48 b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b35 : ¬ v 35 := u4x3 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b59 : ¬ v 59 := u5x0 h.g29.c4817 b15 b76 b83 (neg2 b85)
  have b63 : v 63 := u5x3 h.g11.c2206 (neg2 b85) b15 (neg2 b52) b70
  have b31 : v 31 := u4x0 h.g15.c3108 b33 b59 b35
  have b43 : v 43 := u5x1 h.g30.c4925 (neg2 b63) b76 b83 (neg2 b85)
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d12848 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 77 ∨ v 38 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b90 : v 90 := u5x0 (d12846 v h) b38 b42 (neg2 b29) b7
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b73 : v 73 := u6x0 (d12847 v h) b77 b38 b42 (neg2 b29) b7
  have b54 : v 54 := u5x2 h.g20.c3687 (neg2 b73) b38 (neg2 b62) b42
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b20 : v 20 := u4x1 h.g12.c2347 (neg2 b90) (neg2 b52) b70
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b55 : ¬ v 55 := u4x1 h.g19.c3591 b38 b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b45 : v 45 := u6x0 (d12845 v h) b38 b41 (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b59 : ¬ v 59 := u5x0 h.g29.c4817 b15 b76 b83 (neg2 b85)
  have b63 : v 63 := u5x3 h.g11.c2206 (neg2 b85) b15 (neg2 b52) b70
  have b31 : v 31 := u4x0 h.g15.c3108 b33 b59 b35
  have b43 : v 43 := u5x1 h.g30.c4925 (neg2 b63) b76 b83 (neg2 b85)
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d12849 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 38 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b90 : v 90 := u5x0 (d12846 v h) b38 b42 (neg2 b29) b7
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3591 b38 b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b73 : v 73 := u6x0 (d12847 v h) b77 b38 b42 (neg2 b29) b7
  have b54 : v 54 := u5x2 h.g20.c3687 (neg2 b73) b38 (neg2 b62) b42
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b20 : v 20 := u4x1 h.g12.c2347 (neg2 b90) (neg2 b52) b70
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b35 : v 35 := u6x0 (d12848 v h) b77 b38 b42 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b57 : ¬ v 57 := u4x0 (d11639 v h) b76 b83 b43
  exact u4x4 h.g10.c1749 b15 (neg2 b52) b57 b21

theorem d12850 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 48 ∨ ¬ v 34 ∨ ¬ v 21 ∨ ¬ v 49 ∨ ¬ v 56 ∨ ¬ v 90 ∨ ¬ v 52 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c273 (neg2 b34) (neg2 b21) (neg2 b35)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  exact u4x4 h.g12.c2347 (neg2 b90) b20 (neg2 b52) b70

theorem d12852 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 73 ∨ ¬ v 20 ∨ ¬ v 34 ∨ v 87 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b18 : ¬ v 18 := u4x0 h.g2.c269 (neg2 b32) (neg2 b20) (neg2 b34)
  exact u4x4 h.g35.c6496 b18 b73 b39 b87

theorem d12853 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 46 ∨ ¬ v 39 ∨ v 82 ∨ ¬ v 56 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b44 : ¬ v 44 := u4x1 h.g4.c428 (neg2 b37) (neg2 b39) (neg2 b46)
  exact u4x4 h.g32.c5403 (neg2 b56) b44 b30 b82

theorem d12854 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 38 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b77 : v 77 := u5x0 (d12849 v h) b38 b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b90 : v 90 := u5x0 (d12846 v h) b38 b42 (neg2 b29) b7
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b87 : ¬ v 87 := u4x3 h.g34.c6200 (neg2 b62) b38 b76
  have b21 : v 21 := u4x0 h.g46.c8125 (neg2 b77) b42 b87
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b35 : ¬ v 35 := u9x0 (d12850 v h) b48 (neg2 b34) (neg2 b21) (neg2 b49) (neg2 b56) (neg2 b90) (neg2 b52) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b91 : ¬ v 91 := u4x3 h.g48.c8495 (neg2 b62) b42 b76
  have b55 : ¬ v 55 := u4x1 h.g19.c3591 b38 b41 b42
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b6 : v 6 := u9x3 (d11114 v h) b55 b33 b41 b43 b35 b42 b7 b70
  have b83 : v 83 := u5x3 h.g30.c4925 (neg2 b63) b43 b76 (neg2 b85)
  have b20 : v 20 := u4x1 h.g12.c2347 (neg2 b90) (neg2 b52) b70
  have b69 : v 69 := u5x4 h.g26.c4441 (neg2 b83) b48 b55 (neg2 b63)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b73 : ¬ v 73 := u4x2 h.g34.c6397 (neg2 b69) b38 b91
  have b82 : ¬ v 82 := u4x2 h.g38.c7142 b19 b73 (neg2 b89)
  have b68 : v 68 := u4x3 h.g10.c1945 (neg2 b75) b19 b61
  have b32 : ¬ v 32 := u6x0 (d12852 v h) b73 (neg2 b20) (neg2 b34) b87 (neg2 b29)
  have b39 : v 39 := u4x2 h.g37.c7027 (neg2 b68) b32 b91
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  have b37 : ¬ v 37 := u6x0 (d12853 v h) (neg2 b46) (neg2 b39) b82 (neg2 b56) (neg2 b29)
  have b30 : v 30 := u4x1 h.g32.c5731 (neg2 b68) b37 b91
  have b16 : v 16 := u4x0 h.g31.c5173 b73 b37 b87
  exact u4x4 h.g2.c262 (neg2 b16) (neg2 b30) (neg2 b20) (neg2 b34)

theorem d12855 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b52 : v 52 := u4x1 h.g19.c3579 b38 (neg2 b62) b42
  have b45 : v 45 := u6x0 (d12845 v h) b38 b41 (neg2 b62) b42 (neg2 b29)
  have b90 : v 90 := u5x0 (d12846 v h) b38 b42 (neg2 b29) b7
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b91 : ¬ v 91 := u4x3 h.g48.c8495 (neg2 b62) b42 b76
  have b87 : ¬ v 87 := u4x3 h.g34.c6200 (neg2 b62) b38 b76
  have b77 : v 77 := u5x0 (d12849 v h) b38 b42 (neg2 b29) b7
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b21 : v 21 := u4x0 h.g46.c8125 (neg2 b77) b42 b87
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b35 : ¬ v 35 := u9x0 (d12850 v h) b48 (neg2 b34) (neg2 b21) (neg2 b49) (neg2 b56) (neg2 b90) (neg2 b52) (neg2 b29)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b43 : v 43 := u5x0 (d12854 v h) b38 b42 (neg2 b29) b7
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  exact u4x4 h.g34.c6406 (neg2 b69) b38 b31 b91

theorem d12856 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 63 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 38 ∨ v 33 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b82 : ¬ v 82 := u4x3 h.g40.c7377 (neg2 b63) b47 b33
  exact u4x4 h.g33.c5997 (neg2 b54) b31 b82 b45

theorem d12857 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 87 ∨ ¬ v 52 ∨ ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b21 : v 21 := u4x0 h.g46.c8125 (neg2 b77) b42 b87
  have b35 : ¬ v 35 := u9x0 (d12850 v h) b48 (neg2 b34) (neg2 b21) (neg2 b49) (neg2 b56) (neg2 b90) (neg2 b52) (neg2 b29)
  have b59 : v 59 := u4x2 h.g15.c3108 b31 b33 b35
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b43 : ¬ v 43 := u7x0 (d12856 v h) (neg2 b63) (neg2 b54) b31 (neg2 b38) b33 (neg2 b40)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b20 : v 20 := u4x1 h.g12.c2347 (neg2 b90) (neg2 b52) b70
  have b15 : v 15 := u5x1 h.g11.c2209 (neg2 b85) (neg2 b52) (neg2 b59) b70
  exact u4x4 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b20) (neg2 b34)

theorem d12858 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 89 ∨ v 76 ∨ v 55 ∨ ¬ v 90 ∨ ¬ v 54 ∨ ¬ v 38 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b63 : v 63 := u6x3 (d10960 v h) (neg2 b89) b41 (neg2 b29) (neg2 b36) b70
  have b43 : v 43 := u4x1 h.g30.c4926 (neg2 b63) b76 b83
  exact u7x7 (d12856 v h) (neg2 b43) (neg2 b63) (neg2 b54) b31 (neg2 b38) b33 (neg2 b40)

theorem d12859 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 89 ∨ ¬ v 90 ∨ v 91 ∨ ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b55 : ¬ v 55 := u4x2 h.g22.c3969 (neg2 b90) b41 b42
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b77 : v 77 := u10x0 (d12858 v h) (neg2 b89) b76 b55 (neg2 b90) (neg2 b54) (neg2 b38) b41 (neg2 b40) (neg2 b29)
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b87 : v 87 := u9x1 (d12857 v h) (neg2 b77) (neg2 b52) (neg2 b89) (neg2 b90) (neg2 b54) b42 (neg2 b29) b7
  have b80 : ¬ v 80 := u4x2 h.g33.c5999 (neg2 b54) b31 (neg2 b87)
  have b82 : v 82 := u4x2 h.g33.c5996 (neg2 b54) b31 (neg2 b87)
  have b19 : v 19 := u4x0 h.g39.c7157 b33 b80 (neg2 b89)
  have b68 : ¬ v 68 := u4x0 h.g41.c7510 b33 (neg2 b82) b91
  have b61 : ¬ v 61 := u4x0 h.g40.c7322 b33 (neg2 b82) (neg2 b89)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b36) (neg2 b19) (neg2 b40)
  have b17 : ¬ v 17 := u4x0 h.g2.c286 (neg2 b38) (neg2 b19) (neg2 b40)
  have b73 : ¬ v 73 := u5x0 h.g10.c1882 b17 (neg2 b52) b61 b68
  exact u4x4 h.g27.c4520 b15 b73 b80 (neg2 b85)

theorem d12860 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 52 ∨ ¬ v 77 ∨ ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 49 ∨ v 91 ∨ ¬ v 38 ∨ v 33 ∨ ¬ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b68 : ¬ v 68 := u4x0 h.g41.c7510 b33 (neg2 b82) b91
  have b26 : v 26 := u4x0 h.g39.c7178 (neg2 b75) (neg2 b82) (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7322 b33 (neg2 b82) (neg2 b89)
  have b5 : v 5 := u4x0 h.g38.c7097 (neg2 b75) (neg2 b82) (neg2 b89)
  have b47 : v 47 := u4x1 h.g24.c4240 (neg2 b75) b61 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b57 : v 57 := u4x2 h.g12.c2388 b22 b50 b28
  exact u4x4 h.g4.c474 b3 b52 (neg2 b57) b7

theorem d12861 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 19 ∨ v 57 ∨ v 50 ∨ ¬ v 21 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b28 : ¬ v 28 := u4x3 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d12862 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 88 ∨ v 74 ∨ ¬ v 27 ∨ ¬ v 68 ∨ ¬ v 34 ∨ v 91 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b30 : v 30 := u4x1 h.g32.c5731 (neg2 b68) b37 b91
  have b23 : v 23 := u4x0 h.g31.c5200 b74 b37 b88
  exact u4x4 h.g2.c325 (neg2 b23) (neg2 b30) (neg2 b27) (neg2 b34)

theorem d12863 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ v 91 ∨ ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b55 : ¬ v 55 := u4x2 h.g22.c3969 (neg2 b90) b41 b42
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b77 : v 77 := u10x0 (d12858 v h) (neg2 b89) b76 b55 (neg2 b90) (neg2 b54) (neg2 b38) b41 (neg2 b40) (neg2 b29)
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b52 : ¬ v 52 := u8x0 (d12859 v h) (neg2 b89) (neg2 b90) b91 (neg2 b54) b42 (neg2 b29) b7
  have b82 : ¬ v 82 := u11x0 (d12860 v h) b52 (neg2 b77) (neg2 b89) (neg2 b75) (neg2 b49) b91 (neg2 b38) b33 (neg2 b40) b7
  have b45 : v 45 := u4x3 h.g33.c5997 (neg2 b54) b31 b82
  have b87 : ¬ v 87 := u4x3 h.g33.c5996 (neg2 b54) b31 b82
  have b43 : ¬ v 43 := u4x1 h.g4.c422 (neg2 b36) (neg2 b38) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b40)
  have b21 : v 21 := u4x0 h.g46.c8125 (neg2 b77) b42 b87
  have b50 : ¬ v 50 := u9x0 (d12807 v h) b43 (neg2 b77) b76 b55 b33 b48 b42 b7
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b63 : v 63 := u6x3 (d10960 v h) (neg2 b89) b41 (neg2 b29) (neg2 b36) b70
  have b84 : v 84 := u4x2 h.g34.c6373 (neg2 b68) b31 b91
  have b59 : v 59 := u4x2 h.g15.c3107 b31 b33 (neg2 b68)
  have b83 : v 83 := u5x3 h.g30.c4925 (neg2 b63) b43 b76 (neg2 b85)
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b19 : v 19 := u4x1 h.g12.c2326 (neg2 b89) (neg2 b59) b70
  have b69 : v 69 := u5x4 h.g26.c4441 (neg2 b83) b48 b55 (neg2 b63)
  have b26 : ¬ v 26 := u6x0 (d12861 v h) (neg2 b19) b57 b50 (neg2 b21) (neg2 b40)
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  have b60 : ¬ v 60 := u4x2 h.g14.c2974 (neg2 b89) b26 b70
  have b32 : v 32 := u4x0 h.g16.c3134 b33 b60 (neg2 b68)
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b74 : ¬ v 74 := u4x2 h.g38.c7045 (neg2 b69) b39 b91
  have b88 : ¬ v 88 := u4x3 h.g37.c6848 (neg2 b62) b39 b76
  have b37 : v 37 := u7x0 (d12862 v h) b88 b74 (neg2 b27) (neg2 b68) (neg2 b34) b91
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b44 : ¬ v 44 := u4x1 h.g4.c427 (neg2 b37) (neg2 b38) (neg2 b45)
  exact u4x4 h.g32.c5403 (neg2 b56) b44 b30 b82

theorem d12864 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 91 ∨ ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b76 : ¬ v 76 := u5x1 (d12844 v h) (neg2 b90) b41 (neg2 b40) b42
  have b34 : v 34 := u4x1 h.g43.c7811 (neg2 b54) b41 (neg2 b90)
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b89 : ¬ v 89 := u7x0 (d12863 v h) (neg2 b90) b91 (neg2 b54) b42 (neg2 b29) b7
  have b80 : ¬ v 80 := u4x2 h.g33.c5998 (neg2 b54) b31 b89
  have b35 : v 35 := u4x1 h.g47.c8296 (neg2 b54) b42 b89
  have b82 : v 82 := u4x2 h.g33.c5995 (neg2 b54) b31 b89
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g41.c7510 b33 (neg2 b82) b91
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b71 : ¬ v 71 := u5x0 h.g24.c4129 b43 (neg2 b56) b48 b68
  have b45 : ¬ v 45 := u4x1 h.g4.c433 (neg2 b38) (neg2 b40) (neg2 b47)
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b66 : v 66 := u4x3 h.g23.c4075 b45 (neg2 b56) b48
  have b73 : ¬ v 73 := u5x0 h.g24.c4183 b45 (neg2 b56) b48 b68
  have b19 : v 19 := u5x1 h.g41.c7456 (neg2 b66) b33 (neg2 b82) b91
  have b15 : v 15 := u4x0 h.g27.c4520 b73 b80 (neg2 b85)
  exact u4x4 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b19) (neg2 b40)

theorem d12865 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 15 ∨ v 83 ∨ v 56 ∨ v 70 ∨ v 90 ∨ ¬ v 54 ∨ v 31 ∨ ¬ v 38 ∨ ¬ v 40 ∨ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b45 : ¬ v 45 := u4x1 h.g4.c433 (neg2 b38) (neg2 b40) (neg2 b47)
  have b80 : ¬ v 80 := u4x2 h.g33.c6000 (neg2 b54) b31 b45
  have b63 : ¬ v 63 := u5x0 h.g34.c6238 b45 b31 b83 b90
  have b71 : ¬ v 71 := u4x1 h.g27.c4530 b15 b80 b43
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  exact u4x4 h.g45.c8062 b7 b71 b42 b85

theorem d12866 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 91 ∨ ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b90 : ¬ v 90 := u6x0 (d12864 v h) b91 (neg2 b54) b42 (neg2 b29) b7
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b70 : ¬ v 70 := u4x0 h.g45.c8046 b48 (neg2 b76) b41
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b34 : v 34 := u5x1 h.g43.c7803 (neg2 b54) (neg2 b76) b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7857 b48 (neg2 b76) b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b47 : ¬ v 47 := u12x0 (d12865 v h) b15 b83 b56 b70 b90 (neg2 b54) b31 (neg2 b38) (neg2 b40) b42 b7
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b63 : ¬ v 63 := u5x0 h.g40.c7372 b47 b33 b83 b90
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b89 : ¬ v 89 := u5x0 h.g18.c3440 b33 b56 b63 (neg2 b68)
  exact u4x4 h.g33.c5995 (neg2 b54) b31 b82 b89

theorem d12867 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b90 : ¬ v 90 := u6x0 (d12864 v h) b91 (neg2 b54) b42 (neg2 b29) b7
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b48 : v 48 := u6x0 (d12866 v h) b91 (neg2 b54) b42 (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b45 : v 45 := u4x3 h.g33.c5997 (neg2 b54) b31 b82
  have b43 : ¬ v 43 := u9x7 (d11467 v h) (neg2 b36) b90 (neg2 b54) b77 (neg2 b62) b82 (neg2 b29) (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b40)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  exact u4x4 h.g7.c879 (neg2 b84) b7 b55 (neg2 b57)

theorem d12868 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b91 : v 91 := u5x0 (d12867 v h) (neg2 b54) b42 (neg2 b29) b7
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b77 : ¬ v 77 := u4x1 h.g46.c8072 b7 b42 (neg2 b91)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b55 : ¬ v 55 := u4x2 h.g22.c3996 (neg2 b91) b42 b41
  have b76 : v 76 := u4x2 h.g48.c8495 (neg2 b62) b42 (neg2 b91)
  have b48 : v 48 := u4x1 h.g44.c7857 (neg2 b56) (neg2 b76) b41
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b84 : v 84 := u6x3 (d12727 v h) (neg2 b70) b77 (neg2 b71) b34 b42
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b43 : v 43 := u4x0 h.g23.c4016 (neg2 b56) b57 (neg2 b70)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b82 : v 82 := u9x5 (d11467 v h) (neg2 b36) b90 (neg2 b54) b77 (neg2 b62) (neg2 b29) (neg2 b43) (neg2 b70)
  exact u5x5 h.g42.c7565 (neg2 b70) b47 b33 (neg2 b82) (neg2 b89)

theorem d12869 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 76 ∨ v 41 ∨ ¬ v 62 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u5x0 (d9367 v h) b33 b34 b42 (neg2 b62)
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b57 : ¬ v 57 := u4x0 (d11639 v h) b76 b83 b43
  exact u4x4 h.g23.c4016 b43 (neg2 b56) b57 (neg2 b70)

theorem d12871 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 64 ∨ v 78 ∨ ¬ v 75 ∨ ¬ v 56 ∨ v 91 ∨ v 31 ∨ ¬ v 38 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : v 82 := u4x3 h.g33.c6051 (neg2 b56) b45 b31
  have b3 : v 3 := u4x0 h.g33.c5808 b31 b78 b45
  have b5 : v 5 := u5x1 h.g40.c7393 (neg2 b64) (neg2 b75) (neg2 b82) b91
  exact u4x4 h.g0.c97 (neg2 b3) (neg2 b38) (neg2 b5) (neg2 b40)

theorem d12872 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 75 ∨ v 48 ∨ v 69 ∨ ¬ v 56 ∨ v 55 ∨ v 91 ∨ v 76 ∨ v 31 ∨ ¬ v 38 ∨ v 33 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b78 : ¬ v 78 := u5x0 h.g25.c4309 b43 b55 b48 b69
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b45 : v 45 := u9x0 (d12871 v h) (neg2 b64) b78 (neg2 b75) (neg2 b56) b91 b31 (neg2 b38) (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b40)
  have b68 : v 68 := u5x4 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48
  have b59 : v 59 := u4x2 h.g15.c3107 b31 b33 (neg2 b68)
  have b19 : v 19 := u5x1 h.g39.c7248 (neg2 b59) b76 b83 b47
  have b15 : v 15 := u5x1 h.g29.c4818 (neg2 b59) b76 b83 b43
  exact u4x4 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b19) (neg2 b40)

theorem d12873 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 40 ∨ v 48 ∨ v 69 ∨ ¬ v 56 ∨ v 55 ∨ v 91 ∨ v 76 ∨ v 31 ∨ ¬ v 38 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : v 43 := u12x0 (d12872 v h) (neg2 b75) b48 b69 (neg2 b56) b55 b91 b76 b31 (neg2 b38) b33 (neg2 b40)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b82 : ¬ v 82 := u5x0 h.g26.c4426 b47 (neg2 b56) b48 b69
  exact u4x4 h.g33.c6051 (neg2 b56) b45 b31 b82

theorem d12874 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b62 : v 62 := u4x0 (d12811 v h) b42 b7 (neg2 b29)
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b41 : ¬ v 41 := u4x0 (d12842 v h) b42 (neg2 b29) b7
  have b38 : v 38 := u4x0 (d12855 v h) b42 (neg2 b29) b7
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b54 : ¬ v 54 := u4x0 (d12868 v h) b42 (neg2 b29) b7
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  have b91 : ¬ v 91 := u4x3 h.g48.c8495 (neg2 b62) b42 b76
  have b55 : ¬ v 55 := u4x2 h.g22.c3969 (neg2 b90) b41 b42
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b48 : ¬ v 48 := u6x0 (d12869 v h) b76 b41 (neg2 b62) b42 (neg2 b29)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  exact u11x11 (d12873 v h) (neg2 b75) (neg2 b40) b48 b69 (neg2 b56) b55 b91 b76 b31 (neg2 b38) b33

theorem d12875 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 38 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b34 : v 34 := u4x2 h.g16.c3114 b31 b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b59 : v 59 := u4x2 h.g15.c3108 b31 b33 b35
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b91 : v 91 := u11x6 (d12873 v h) (neg2 b75) (neg2 b40) b48 b69 (neg2 b56) b55 b76 b31 (neg2 b38) b33
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b21 : v 21 := u5x1 h.g48.c8426 (neg2 b59) b35 b83 (neg2 b91)
  have b15 : v 15 := u5x1 h.g11.c2011 (neg2 b78) b55 (neg2 b59) b69
  exact u4x4 h.g2.c279 (neg2 b15) (neg2 b36) (neg2 b21) (neg2 b42)

theorem d12876 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b61 : ¬ v 61 := u4x2 h.g15.c3111 b31 b33 b35
  have b34 : v 34 := u4x2 h.g16.c3114 b31 b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b69 : v 69 := u9x0 (d12875 v h) (neg2 b38) b55 (neg2 b56) (neg2 b40) b76 b48 (neg2 b29) b7
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b49 : v 49 := u4x1 h.g25.c4293 (neg2 b77) (neg2 b56) b48
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b45 : ¬ v 45 := u4x1 h.g4.c435 (neg2 b38) (neg2 b42) (neg2 b49)
  have b68 : v 68 := u5x4 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48
  have b82 : v 82 := u4x2 h.g33.c5997 (neg2 b54) b31 b45
  exact u4x4 h.g41.c7512 (neg2 b68) b33 (neg2 b82) b47

theorem d12878 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 75 ∨ ¬ v 69 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b38 : ¬ v 38 := u8x0 (d12876 v h) b55 (neg2 b56) (neg2 b40) b76 b48 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b34 : v 34 := u4x2 h.g44.c7866 (neg2 b56) b48 b41
  have b52 : v 52 := u4x1 h.g19.c3581 b38 b41 (neg2 b69)
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b49 : v 49 := u4x1 h.g25.c4293 (neg2 b77) (neg2 b56) b48
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b68 : v 68 := u5x4 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b91 : ¬ v 91 := u4x3 h.g46.c8078 b7 b35 (neg2 b84)
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b90 : v 90 := u4x3 h.g34.c6199 (neg2 b62) b38 b76
  have b87 : ¬ v 87 := u4x3 h.g34.c6200 (neg2 b62) b38 b76
  have b73 : ¬ v 73 := u4x2 h.g34.c6397 (neg2 b69) b38 b91
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b20 : v 20 := u4x1 h.g12.c2347 (neg2 b90) (neg2 b52) b70
  have b32 : ¬ v 32 := u6x0 (d12852 v h) b73 (neg2 b20) (neg2 b34) b87 (neg2 b29)
  have b39 : v 39 := u4x2 h.g37.c7027 (neg2 b68) b32 b91
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d12879 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 56 ∨ v 33 ∨ v 48 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  exact u4x4 h.g44.c7860 (neg2 b56) b48 b34 b82

theorem d12880 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 55 ∨ ¬ v 56 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : v 34 := u5x0 (d12879 v h) (neg2 b56) b33 b48 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b69 : ¬ v 69 := u10x2 (d12878 v h) b41 (neg2 b75) b55 (neg2 b56) (neg2 b40) b76 b48 (neg2 b29) b7
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b38 : ¬ v 38 := u8x0 (d12876 v h) b55 (neg2 b56) (neg2 b40) b76 b48 (neg2 b29) b7
  have b49 : v 49 := u4x1 h.g47.c8346 (neg2 b56) b35 b82
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b78 : ¬ v 78 := u5x0 h.g25.c4309 b43 b55 b48 b69
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b71 : ¬ v 71 := u4x2 h.g28.c4746 (neg2 b56) b43 b82
  have b68 : v 68 := u5x4 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b31 : v 31 := u4x1 h.g34.c6379 (neg2 b68) b38 b91
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b3 : ¬ v 3 := u4x0 h.g0.c77 (neg2 b31) (neg2 b6) (neg2 b34)
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  exact u5x5 h.g34.c6253 (neg2 b64) b3 b77 b38 b91

theorem d12881 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 56 ∨ ¬ v 40 ∨ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  exact u4x4 h.g23.c4023 b43 (neg2 b56) b48 b49

theorem d12882 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b34 : v 34 := u5x0 (d12879 v h) (neg2 b56) b33 b48 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b47 : ¬ v 47 := u5x0 (d12881 v h) (neg2 b56) (neg2 b40) b48 (neg2 b42)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b68 : v 68 := u5x4 h.g24.c4237 (neg2 b75) b47 (neg2 b56) b48
  have b49 : v 49 := u5x4 h.g24.c4239 (neg2 b75) b47 (neg2 b56) b48
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b55 : v 55 := u8x1 (d12880 v h) b82 (neg2 b56) (neg2 b40) b76 b48 (neg2 b29) b7
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b90 : ¬ v 90 := u5x0 h.g22.c3964 b41 (neg2 b55) (neg2 b62) b70
  have b37 : v 37 := u4x1 h.g32.c5551 (neg2 b62) b76 b90
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  exact u4x4 h.g32.c5403 (neg2 b56) b44 b30 b82

theorem d12883 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 90 ∨ ¬ v 49 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b56 : ¬ v 56 := u6x0 (d12882 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b85 : v 85 := u4x3 h.g46.c8077 b7 b35 (neg2 b84)
  have b61 : ¬ v 61 := u4x3 h.g17.c3327 (neg2 b84) b35 b33
  have b37 : v 37 := u4x1 h.g32.c5551 (neg2 b62) b76 b90
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  exact u4x4 h.g31.c5160 b2 b30 b78 b44

theorem d12884 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 55 ∨ v 90 ∨ ¬ v 49 ∨ ¬ v 40 ∨ v 76 ∨ ¬ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b37 : v 37 := u4x1 h.g32.c5551 (neg2 b62) b76 b90
  have b38 : v 38 := u4x1 h.g34.c6199 (neg2 b62) b76 b90
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b79 : ¬ v 79 := u4x2 h.g32.c5730 (neg2 b68) b30 b44
  have b12 : v 12 := u4x0 h.g38.c7131 b33 b79 b47
  exact u7x7 (d12785 v h) (neg2 b12) b79 b32 b31 (neg2 b39) (neg2 b38) (neg2 b40)

theorem d12885 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 34 ∨ v 68 ∨ v 50 ∨ v 41 ∨ v 47 ∨ ¬ v 49 ∨ v 33 ∨ v 48 ∨ ¬ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g4.c431 (neg2 b37) (neg2 b42) (neg2 b49)
  have b30 : ¬ v 30 := u4x2 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b37)
  have b65 : v 65 := u4x3 h.g23.c4057 b44 b47 b48
  have b72 : ¬ v 72 := u5x0 h.g24.c4165 b44 b47 b48 b68
  have b58 : v 58 := u4x2 h.g15.c3081 b30 b33 b35
  have b13 : v 13 := u4x0 h.g42.c7605 b72 b41 b48
  have b8 : v 8 := u4x0 h.g8.c1094 b50 (neg2 b58) (neg2 b65)
  exact u4x4 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b13) (neg2 b34)

theorem d12886 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 41 ∨ ¬ v 49 ∨ v 82 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b56 : ¬ v 56 := u6x0 (d12882 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b75 : ¬ v 75 := u8x0 (d12883 v h) b90 (neg2 b49) (neg2 b40) b76 b48 (neg2 b29) b7
  have b55 : ¬ v 55 := u5x0 h.g43.c7815 b41 b75 b82 b48
  have b68 : ¬ v 68 := u8x0 (d12884 v h) b55 b90 (neg2 b49) (neg2 b40) b76 (neg2 b42) (neg2 b29)
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b37 : ¬ v 37 := u11x0 (d12885 v h) (neg2 b34) b68 b50 b41 b47 (neg2 b49) b33 b48 (neg2 b42) (neg2 b29)
  have b62 : ¬ v 62 := u4x0 h.g32.c5551 b37 b76 b90
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b83 : v 83 := u5x3 h.g30.c4925 (neg2 b63) b43 b76 (neg2 b85)
  have b69 : v 69 := u5x4 h.g26.c4441 (neg2 b83) b48 b55 (neg2 b63)
  have b51 : v 51 := u4x1 h.g19.c3554 b37 b41 (neg2 b69)
  have b8 : ¬ v 8 := u7x0 (d12809 v h) b91 (neg2 b69) b84 (neg2 b40) (neg2 b34) (neg2 b29)
  exact u5x5 h.g27.c4601 (neg2 b51) b8 b75 b82 (neg2 b85)

theorem d12887 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 49 ∨ v 82 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b56 : ¬ v 56 := u6x0 (d12882 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b75 : ¬ v 75 := u8x0 (d12883 v h) b90 (neg2 b49) (neg2 b40) b76 b48 (neg2 b29) b7
  have b55 : ¬ v 55 := u5x0 h.g43.c7815 b41 b75 b82 b48
  have b68 : ¬ v 68 := u8x0 (d12884 v h) b55 b90 (neg2 b49) (neg2 b40) b76 (neg2 b42) (neg2 b29)
  have b71 : ¬ v 71 := u5x0 h.g24.c4138 b43 b47 b48 b68
  have b34 : ¬ v 34 := u9x0 (d12886 v h) b41 (neg2 b49) b82 (neg2 b40) b76 b48 (neg2 b29) b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b85 : ¬ v 85 := u8x3 (d11286 v h) b33 b35 b34 b43 b47 b41 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4327 b43 b47 b48 b69
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d12888 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 82 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b41 : v 41 := u8x0 (d12887 v h) (neg2 b49) b82 (neg2 b40) b76 b48 (neg2 b29) b7
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b6 : v 6 := u5x1 h.g44.c7887 (neg2 b64) b34 b84 b48
  have b5 : v 5 := u5x1 h.g40.c7401 (neg2 b64) b33 b84 b47
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12889 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b56 : ¬ v 56 := u6x0 (d12882 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : ¬ v 49 := u7x0 (d12888 v h) b82 (neg2 b40) b76 b48 (neg2 b29) b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b46 : v 46 := u4x0 h.g24.c4113 b47 b48 b49
  have b44 : v 44 := u4x0 h.g23.c4059 b47 b48 b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b74 : ¬ v 74 := u5x0 h.g20.c3709 b39 b54 b61 b68
  have b88 : ¬ v 88 := u5x0 h.g22.c3898 b39 b56 b63 b70
  have b23 : v 23 := u4x0 h.g32.c5218 b30 b37 b88
  have b22 : v 22 := u4x0 h.g27.c4549 b74 (neg2 b78) b88
  exact u4x4 h.g3.c358 (neg2 b22) (neg2 b43) (neg2 b23) (neg2 b44)

theorem d12890 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b82 : v 82 := u6x0 (d12889 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b34 : v 34 := u4x2 h.g17.c3276 (neg2 b82) b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b56 : ¬ v 56 := u6x0 (d12882 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b55 : v 55 := u5x2 h.g25.c4311 (neg2 b78) b43 b48 b49
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b63 : ¬ v 63 := u4x0 h.g30.c4929 b43 b76 (neg2 b78)
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b77 : ¬ v 77 := u7x0 (d11798 v h) (neg2 b50) b33 b41 b48 b7 b49
  have b6 : v 6 := u4x2 (d11674 v h) (neg2 b50) (neg2 b78) b7
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b68 : ¬ v 68 := u5x0 h.g41.c7492 b33 b77 (neg2 b82) b91
  have b32 : ¬ v 32 := u7x0 (d10518 v h) b71 (neg2 b34) (neg2 b6) b85 (neg2 b36) (neg2 b29)
  have b26 : v 26 := u4x1 h.g13.c2593 (neg2 b75) b61 b68
  have b60 : v 60 := u4x2 h.g16.c3135 b32 b33 b35
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  exact u5x5 h.g29.c4848 (neg2 b60) b22 b76 (neg2 b78) b43

theorem d12891 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b56 : ¬ v 56 := u6x0 (d12882 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b82 : v 82 := u6x0 (d12889 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b34 : v 34 := u4x2 h.g17.c3276 (neg2 b82) b33 b35
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b49 : v 49 := u6x0 (d12890 v h) (neg2 b40) b76 b48 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b68 : ¬ v 68 := u4x0 h.g41.c7512 b33 (neg2 b82) b47
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b37 : v 37 := u4x1 h.g32.c5551 (neg2 b62) b76 b90
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  exact u11x11 (d12885 v h) (neg2 b37) (neg2 b34) b68 b50 b41 b47 (neg2 b49) b33 b48 (neg2 b42) (neg2 b29)

theorem d12892 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 71 ∨ v 75 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 89 ∨ ¬ v 64 ∨ v 62 ∨ v 63 ∨ v 70 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b32 : ¬ v 32 := u7x0 (d10876 v h) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  have b4 : v 4 := u5x1 h.g37.c6913 (neg2 b64) b32 b84 b91
  have b41 : v 41 := u4x1 h.g44.c7821 (neg2 b55) b75 b48
  have b6 : ¬ v 6 := u4x2 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b41)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  exact u5x5 h.g44.c7887 (neg2 b64) b6 b34 b84 b48

theorem d12893 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 6 ∨ v 78 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d12894 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 33 ∨ ¬ v 69 ∨ v 47 ∨ ¬ v 49 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b41 : v 41 := u5x3 h.g44.c7846 (neg2 b56) b48 b75 b89
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b78 : ¬ v 78 := u4x3 h.g28.c4740 (neg2 b56) b43 b75
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b39 : ¬ v 39 := u7x0 (d12893 v h) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)
  have b60 : v 60 := u4x2 h.g20.c3620 b39 b40 (neg2 b69)
  have b26 : v 26 := u5x1 h.g39.c7281 (neg2 b60) b76 b40 b47
  have b22 : v 22 := u5x1 h.g29.c4844 (neg2 b60) b76 b83 (neg2 b85)
  exact u4x4 h.g2.c319 (neg2 b22) (neg2 b29) (neg2 b26) (neg2 b33)

theorem d12895 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b33 : v 33 := u4x1 h.g17.c3270 (neg2 b82) b62 b35
  have b5 : v 5 := u4x1 h.g6.c839 (neg2 b82) b62 (neg2 b64)
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b56 : ¬ v 56 := u9x0 (d12894 v h) (neg2 b33) (neg2 b69) b47 (neg2 b49) b76 b48 (neg2 b29) b7
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b71 : v 71 := u13x1 (d12892 v h) b56 b75 (neg2 b5) (neg2 b33) b89 (neg2 b64) b62 b63 b70 b48 (neg2 b29) b7
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  exact u4x4 (d11708 v h) (neg2 b64) b91 (neg2 b71) (neg2 b78)

theorem d12896 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 70 ∨ ¬ v 64 ∨ v 75 ∨ v 71 ∨ v 63 ∨ v 56 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  have b90 : ¬ v 90 := u5x1 (d12573 v h) b56 (neg2 b5) b70 (neg2 b33)
  have b62 : v 62 := u13x7 (d12892 v h) b56 b71 b75 (neg2 b5) (neg2 b33) b89 (neg2 b64) b63 b70 b48 (neg2 b29) b7
  exact u4x4 h.g40.c7333 (neg2 b62) b40 b76 b90

theorem d12897 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 78 ∨ v 56 ∨ v 43 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4929 b43 b76 (neg2 b78)
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b50 : ¬ v 50 := u4x0 (d11720 v h) b75 (neg2 b78) b43
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b33 : ¬ v 33 := u11x0 (d12896 v h) b70 (neg2 b64) b75 b71 b63 b56 b76 b48 (neg2 b29) b7
  have b34 : v 34 := u4x2 h.g17.c3276 (neg2 b82) b33 b35
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  exact u5x5 h.g22.c3973 (neg2 b90) b41 b40 (neg2 b62) b70

theorem d12898 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 75 ∨ v 91 ∨ ¬ v 82 ∨ v 40 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  exact u4x4 h.g21.c3757 (neg2 b75) b40 (neg2 b62) b68

theorem d12899 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 56 ∨ v 43 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b63 : ¬ v 63 := u4x0 h.g30.c4929 b43 b76 (neg2 b78)
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  have b75 : v 75 := u9x0 (d12897 v h) (neg2 b78) b56 b43 (neg2 b82) b76 b48 (neg2 b29) b7
  have b69 : ¬ v 69 := u5x0 h.g41.c7528 b40 (neg2 b75) (neg2 b82) b91
  have b33 : v 33 := u6x0 (d12898 v h) (neg2 b75) b91 (neg2 b82) b40 b35
  have b32 : ¬ v 32 := u7x0 (d10876 v h) (neg2 b33) b71 (neg2 b29) b85 (neg2 b36) (neg2 b5)
  have b68 : ¬ v 68 := u4x0 h.g37.c7021 b32 b84 b91
  have b88 : ¬ v 88 := u5x0 h.g18.c3414 b32 b56 b63 b35
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  have b62 : ¬ v 62 := u4x2 h.g21.c3757 (neg2 b75) b40 b68
  have b26 : v 26 := u4x0 h.g39.c7180 (neg2 b75) b40 b88
  have b53 : v 53 := u4x1 h.g16.c3120 b32 (neg2 b61) b35
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u5x5 h.g13.c2665 (neg2 b78) b22 (neg2 b53) b62 b69

theorem d12900 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 33 ∨ v 69 ∨ ¬ v 83 ∨ ¬ v 6 ∨ ¬ v 82 ∨ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b12 : v 12 := u4x1 h.g9.c1486 (neg2 b82) b62 b69
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  exact u4x4 h.g42.c7620 b13 b34 (neg2 b83) b48

theorem d12901 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 56 ∨ ¬ v 49 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b78 : ¬ v 78 := u8x0 (d12899 v h) b56 b43 (neg2 b82) b76 b48 (neg2 b29) b7
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b83 : v 83 := u5x3 h.g30.c4925 (neg2 b63) b43 b76 (neg2 b85)
  have b6 : v 6 := u4x3 (d11558 v h) (neg2 b85) b56 b7
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b47 : v 47 := u7x0 (d12895 v h) (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b69 : ¬ v 69 := u5x0 h.g41.c7528 b40 (neg2 b75) (neg2 b82) b91
  have b33 : v 33 := u6x0 (d12898 v h) (neg2 b75) b91 (neg2 b82) b40 b35
  have b62 : v 62 := u8x0 (d12900 v h) (neg2 b33) b69 (neg2 b83) (neg2 b6) (neg2 b82) b48 b7
  have b89 : ¬ v 89 := u4x3 h.g40.c7334 (neg2 b62) b40 b76
  have b68 : v 68 := u4x3 h.g21.c3757 (neg2 b75) b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b34 : v 34 := u4x1 h.g45.c7998 (neg2 b68) (neg2 b83) b48
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b70 : v 70 := u5x4 h.g22.c3973 (neg2 b90) b41 b40 (neg2 b62)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b84 : ¬ v 84 := u5x3 h.g47.c8185 (neg2 b50) b7 b35 b89
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b44 : ¬ v 44 := u4x1 h.g3.c408 (neg2 b30) (neg2 b33) (neg2 b47)
  exact u4x4 h.g32.c5553 (neg2 b62) b37 b76 b44

theorem d12902 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 75 ∨ ¬ v 83 ∨ v 56 ∨ v 40 ∨ v 76 ∨ v 48 ∨ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b89 : ¬ v 89 := u4x3 h.g40.c7334 (neg2 b62) b40 b76
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b34 : v 34 := u4x1 h.g18.c3474 (neg2 b90) b56 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b70 : v 70 := u5x4 h.g22.c3973 (neg2 b90) b41 b40 (neg2 b62)
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  exact u4x4 h.g26.c4445 (neg2 b83) b48 b55 (neg2 b70)

theorem d12903 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 62 ∨ ¬ v 83 ∨ ¬ v 6 ∨ v 91 ∨ ¬ v 82 ∨ v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b69 : v 69 := u8x2 (d12900 v h) b62 (neg2 b33) (neg2 b83) (neg2 b6) (neg2 b82) b48 b7
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b77 : v 77 := u4x2 h.g41.c7522 (neg2 b69) b40 b91
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b21 : v 21 := u8x0 (d11148 v h) (neg2 b82) b62 (neg2 b77) b68 b54 (neg2 b6) (neg2 b5)
  exact u4x4 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b21) (neg2 b42)

theorem d12904 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 49 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b78 : ¬ v 78 := u8x0 (d12899 v h) b56 b43 (neg2 b82) b76 b48 (neg2 b29) b7
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b6 : v 6 := u4x3 (d11558 v h) (neg2 b85) b56 b7
  have b83 : v 83 := u5x3 h.g30.c4925 (neg2 b63) b43 b76 (neg2 b85)
  have b75 : ¬ v 75 := u8x0 (d12901 v h) b56 (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b62 : ¬ v 62 := u9x0 (d12902 v h) b75 (neg2 b83) b56 b40 b76 b48 b35 (neg2 b29)
  have b33 : ¬ v 33 := u10x0 (d12903 v h) b62 (neg2 b83) (neg2 b6) b91 (neg2 b82) b40 b48 (neg2 b29) b7
  exact u4x4 h.g17.c3270 (neg2 b82) b33 b62 b35

theorem d12905 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 49 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b56 : v 56 := u7x0 (d12904 v h) (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b47 : v 47 := u7x0 (d12895 v h) (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b41 : v 41 := u4x3 h.g44.c7848 (neg2 b56) b48 b75
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b78 : ¬ v 78 := u4x3 h.g28.c4740 (neg2 b56) b43 b75
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b5 : v 5 := u4x1 (d11554 v h) b63 b70 (neg2 b85)
  have b39 : ¬ v 39 := u7x0 (d12893 v h) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)
  have b46 : v 46 := u4x1 h.g36.c6687 (neg2 b56) b75 b39
  have b55 : ¬ v 55 := u4x0 h.g36.c6658 b39 b75 b89
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  exact u5x5 h.g37.c6913 (neg2 b64) b4 b32 b84 b91

theorem d12906 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 33 ∨ v 50 ∨ v 57 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  exact u4x4 h.g12.c2388 b22 b50 b57 b28

theorem d12908 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 63 ∨ ¬ v 75 ∨ v 70 ∨ ¬ v 82 ∨ v 40 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u5x0 h.g19.c3511 b35 b33 b63 b70
  exact u6x6 (d12898 v h) b33 (neg2 b75) b91 (neg2 b82) b40 b35

theorem d12909 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 57 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 75 ∨ ¬ v 56 ∨ ¬ v 47 ∨ ¬ v 49 ∨ v 40 ∨ v 48 ∨ ¬ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b26 : ¬ v 26 := u7x0 (d12906 v h) (neg2 b33) b50 b57 (neg2 b47) (neg2 b49) (neg2 b29)
  have b88 : v 88 := u4x3 h.g39.c7180 b26 (neg2 b75) b40
  have b39 : v 39 := u5x1 h.g22.c3916 (neg2 b88) b40 b63 b70
  have b25 : v 25 := u5x1 h.g14.c2944 (neg2 b88) b26 b63 b70
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g3.c339 (neg2 b36) (neg2 b25) (neg2 b39)
  have b67 : v 67 := u4x3 h.g23.c4102 b46 (neg2 b56) b48
  exact u4x4 h.g12.c2387 b22 b50 b57 (neg2 b67)

theorem d12910 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 63 ∨ ¬ v 75 ∨ ¬ v 56 ∨ v 43 ∨ ¬ v 82 ∨ v 40 ∨ v 48 ∨ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b91 : ¬ v 91 := u5x0 h.g8.c1073 b7 (neg2 b50) b63 (neg2 b64)
  have b85 : ¬ v 85 := u4x2 (d11552 v h) b63 (neg2 b50) b70
  have b69 : ¬ v 69 := u5x0 h.g41.c7528 b40 (neg2 b75) (neg2 b82) b91
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  exact u5x5 h.g25.c4318 (neg2 b78) b43 (neg2 b56) b48 b69

theorem d12911 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 75 ∨ ¬ v 56 ∨ v 43 ∨ ¬ v 82 ∨ v 40 ∨ v 76 ∨ v 48 ∨ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b83 : v 83 := u4x2 (d11639 v h) (neg2 b57) b76 b43
  have b78 : ¬ v 78 := u4x2 (d11638 v h) (neg2 b57) b76 b43
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  exact u5x5 h.g41.c7528 (neg2 b69) b40 (neg2 b75) (neg2 b82) b91

theorem d12912 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 57 ∨ ¬ v 75 ∨ ¬ v 56 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 82 ∨ v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : v 33 := u7x0 (d12908 v h) b63 (neg2 b75) b70 (neg2 b82) b40 b35
  have b50 : ¬ v 50 := u10x0 (d12910 v h) b63 (neg2 b75) (neg2 b56) b43 (neg2 b82) b40 b48 b35 b7
  exact u12x12 (d12909 v h) b50 b57 (neg2 b33) b63 (neg2 b75) (neg2 b56) (neg2 b47) (neg2 b49) b40 b48 (neg2 b42) (neg2 b29)

theorem d12913 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b47 : v 47 := u7x0 (d12895 v h) (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b56 : v 56 := u7x0 (d12904 v h) (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b75 : v 75 := u7x0 (d12905 v h) (neg2 b49) (neg2 b82) b76 b48 (neg2 b29) b7
  have b57 : ¬ v 57 := u10x0 (d12911 v h) (neg2 b75) (neg2 b56) b43 (neg2 b82) b40 b76 b48 b35 b7
  have b63 : v 63 := u11x0 (d12912 v h) b57 (neg2 b75) (neg2 b56) (neg2 b47) (neg2 b49) (neg2 b82) b40 b48 (neg2 b29) b7
  have b78 : ¬ v 78 := u4x3 h.g30.c4929 (neg2 b63) b43 b76
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  exact u5x5 h.g41.c7528 (neg2 b69) b40 (neg2 b75) (neg2 b82) b91

theorem d12914 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : ¬ v 49 := u6x0 (d12913 v h) (neg2 b82) b76 b48 (neg2 b29) b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  exact u8x8 (d12899 v h) (neg2 b78) b56 b43 (neg2 b82) b76 b48 (neg2 b29) b7

theorem d12915 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 5 ∨ v 50 ∨ v 56 ∨ v 33 ∨ v 84 ∨ ¬ v 82 ∨ v 40 ∨ v 76 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b34 : v 34 := u4x2 h.g17.c3276 (neg2 b82) b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b91 : v 91 := u6x2 (d12898 v h) b33 (neg2 b75) (neg2 b82) b40 b35
  have b68 : v 68 := u4x3 h.g21.c3757 (neg2 b75) b40 (neg2 b62)
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b14 : v 14 := u7x0 (d11809 v h) (neg2 b90) (neg2 b29) b57 b56 b50 (neg2 b34)
  have b19 : ¬ v 19 := u14x0 (d11810 v h) (neg2 b14) (neg2 b62) (neg2 b82) b61 (neg2 b6) (neg2 b91) b76 b56 (neg2 b5) b69 (neg2 b75) b33 (neg2 b42)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b38 : v 38 := u4x1 h.g34.c6200 (neg2 b62) b76 (neg2 b87)
  have b31 : v 31 := u4x1 h.g34.c6374 (neg2 b68) b84 (neg2 b87)
  exact u4x4 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31) (neg2 b38)

theorem d12916 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : ¬ v 49 := u6x0 (d12913 v h) (neg2 b82) b76 b48 (neg2 b29) b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  have b43 : v 43 := u6x0 (d12914 v h) (neg2 b82) b76 b48 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b34 : v 34 := u4x2 h.g17.c3276 (neg2 b82) b33 b35
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b61 : ¬ v 61 := u4x2 h.g17.c3273 (neg2 b82) b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b89 : ¬ v 89 := u4x3 h.g40.c7334 (neg2 b62) b40 b76
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b50 : ¬ v 50 := u7x1 (d11798 v h) (neg2 b77) b33 b41 b48 b7 b49
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b2 : ¬ v 2 := u7x0 (d11892 v h) (neg2 b70) (neg2 b5) b84 (neg2 b6) (neg2 b47) (neg2 b34)
  have b75 : ¬ v 75 := u11x0 (d12915 v h) (neg2 b5) b50 b56 b33 b84 (neg2 b82) b40 b76 (neg2 b29) b7
  have b83 : ¬ v 83 := u9x2 (d12902 v h) (neg2 b62) b75 b56 b40 b76 b48 b35 (neg2 b29)
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8373 b7 b35 b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b14 : v 14 := u7x0 (d11809 v h) (neg2 b90) (neg2 b29) b57 b56 b50 (neg2 b34)
  have b86 : ¬ v 86 := u5x0 h.g7.c930 b2 b56 b63 b7
  have b8 : ¬ v 8 := u4x0 h.g1.c195 (neg2 b36) (neg2 b14) (neg2 b42)
  have b12 : v 12 := u4x0 h.g38.c7135 b33 b40 b86
  have b13 : v 13 := u5x3 h.g9.c1366 (neg2 b78) b8 b55 b69
  exact u4x4 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6) (neg2 b13)

theorem d12917 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 75 ∨ v 70 ∨ ¬ v 78 ∨ v 82 ∨ v 40 ∨ v 76 ∨ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u5x0 h.g43.c7815 b41 b75 b82 b48
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  exact u4x4 (d11571 v h) b62 (neg2 b78) b7 b55

theorem d12918 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 50 ∨ ¬ v 78 ∨ v 49 ∨ v 82 ∨ v 76 ∨ v 48 ∨ ¬ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b57 : ¬ v 57 := u4x1 (d11641 v h) b76 (neg2 b78) b90
  have b64 : ¬ v 64 := u4x0 (d11596 v h) b91 (neg2 b78) b77
  have b8 : v 8 := u4x0 h.g8.c1090 b50 b57 b64
  have b15 : v 15 := u4x0 h.g10.c1738 b50 b57 b64
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b13 : ¬ v 13 := u4x2 h.g1.c194 (neg2 b8) (neg2 b36) (neg2 b41)
  have b21 : ¬ v 21 := u4x2 h.g2.c279 (neg2 b15) (neg2 b36) (neg2 b42)
  have b28 : ¬ v 28 := u4x2 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b42)
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b59 : ¬ v 59 := u5x0 h.g48.c8427 b21 b35 b83 b49
  have b52 : ¬ v 52 := u5x0 h.g47.c8238 b21 b35 b82 b49
  have b24 : v 24 := u4x0 h.g12.c2442 b52 b59 b28
  have b31 : v 31 := u4x0 h.g15.c3096 b52 b34 b35
  exact u4x4 h.g2.c317 (neg2 b22) (neg2 b29) (neg2 b24) (neg2 b31)

theorem d12919 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 83 ∨ ¬ v 63 ∨ ¬ v 55 ∨ v 41 ∨ v 54 ∨ v 49 ∨ ¬ v 43 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b65 : ¬ v 65 := u5x0 h.g44.c7899 b13 b77 (neg2 b83) b48
  have b72 : v 72 := u4x1 h.g42.c7605 b13 b41 b48
  have b37 : v 37 := u4x0 h.g19.c3562 (neg2 b55) b41 b65
  have b44 : v 44 := u5x1 h.g24.c4146 (neg2 b72) b54 (neg2 b63) b49
  exact u4x4 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37) (neg2 b44)

theorem d12920 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b82 : ¬ v 82 := u5x0 (d12916 v h) b76 b48 (neg2 b29) b7
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b41 : ¬ v 41 := u9x0 (d12918 v h) b50 (neg2 b78) b49 b82 b76 b48 (neg2 b42) (neg2 b29)
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b75 : v 75 := u9x1 (d12917 v h) b41 b70 (neg2 b78) b82 b40 b76 b48 b7
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b34 : v 34 := u4x1 h.g45.c7995 (neg2 b68) b84 b48
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b6 : v 6 := u5x3 h.g8.c1069 (neg2 b91) b7 b56 b70
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b13 : v 13 := u9x0 (d12919 v h) (neg2 b83) (neg2 b63) (neg2 b55) b41 b54 b49 (neg2 b43) b48
  have b8 : ¬ v 8 := u4x0 h.g1.c173 (neg2 b29) (neg2 b13) (neg2 b34)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  exact u5x5 h.g9.c1378 (neg2 b78) b8 b12 b62 b69

theorem d12921 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 43 ∨ v 82 ∨ v 48 ∨ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  exact u4x4 h.g23.c4014 b43 b50 b48 b49

theorem d12922 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 62 ∨ v 89 ∨ v 41 ∨ ¬ v 64 ∨ v 43 ∨ v 82 ∨ v 48 ∨ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u4x2 (d11600 v h) b77 (neg2 b64) b43
  have b6 : v 6 := u5x1 h.g44.c7875 (neg2 b64) b77 b41 b48
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b5 : v 5 := u5x2 h.g7.c893 (neg2 b84) b7 b62 (neg2 b64)
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  exact u5x5 h.g44.c7831 (neg2 b55) b41 b34 b82 b89

theorem d12923 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 50 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : ¬ v 43 := u5x0 (d12920 v h) b76 b48 (neg2 b29) b7
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b82 : ¬ v 82 := u5x0 (d12916 v h) b76 b48 (neg2 b29) b7
  have b49 : v 49 := u6x0 (d12921 v h) b43 b82 b48 b35 b7
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b77 : v 77 := u10x0 (d12922 v h) b62 b89 b41 (neg2 b64) b43 b82 b48 b35 b7
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b33 : v 33 := u4x1 h.g40.c7324 (neg2 b61) b40 b90
  have b84 : ¬ v 84 := u4x2 h.g48.c8482 (neg2 b61) b35 b90
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b71 : ¬ v 71 := u4x1 (d11699 v h) (neg2 b64) b84 b43
  have b34 : v 34 := u7x0 (d10573 v h) (neg2 b83) b35 b41 (neg2 b36) (neg2 b29) b70
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b78 : ¬ v 78 := u4x0 (d11584 v h) b62 b7 b5
  have b26 : ¬ v 26 := u7x0 (d12906 v h) (neg2 b33) b50 b57 (neg2 b47) (neg2 b49) (neg2 b29)
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b60 : ¬ v 60 := u5x0 h.g39.c7279 b26 b76 b40 b90
  have b75 : ¬ v 75 := u5x2 h.g40.c7396 (neg2 b64) b5 b40 b91
  have b4 : v 4 := u4x0 h.g4.c515 b5 b60 (neg2 b64)
  have b32 : ¬ v 32 := u4x1 h.g0.c80 (neg2 b4) (neg2 b6) (neg2 b34)
  have b53 : v 53 := u4x1 h.g16.c3120 b32 (neg2 b61) b35
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  have b25 : v 25 := u5x1 h.g35.c6616 (neg2 b53) b32 b82 b89
  have b22 : v 22 := u5x1 h.g28.c4656 (neg2 b53) b75 b82 b43
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d12924 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 54 ∨ v 90 ∨ ¬ v 41 ∨ v 50 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d12925 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b82 : ¬ v 82 := u5x0 (d12916 v h) b76 b48 (neg2 b29) b7
  have b43 : ¬ v 43 := u5x0 (d12920 v h) b76 b48 (neg2 b29) b7
  have b49 : v 49 := u6x0 (d12921 v h) b43 b82 b48 b35 b7
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b41 : v 41 := u6x0 (d12923 v h) b50 b76 b48 (neg2 b29) b7
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b77 : ¬ v 77 := u8x0 (d12924 v h) b54 b90 (neg2 b41) b50 b48 (neg2 b29) b7
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b84 : v 84 := u4x2 (d11600 v h) b77 (neg2 b64) b43
  have b5 : v 5 := u5x1 h.g40.c7387 (neg2 b64) b77 b40 b91
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b39 : ¬ v 39 := u7x0 (d12893 v h) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)
  have b68 : v 68 := u14x8 (d12749 v h) (neg2 b84) (neg2 b6) b35 b43 (neg2 b63) (neg2 b33) b91 b77 b48 b34 b62 (neg2 b29) b7
  exact u4x4 h.g37.c7027 (neg2 b68) b32 b39 b91

theorem d12926 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b40 : ¬ v 40 := u5x0 (d12891 v h) b76 b48 (neg2 b29) b7
  have b82 : ¬ v 82 := u5x0 (d12916 v h) b76 b48 (neg2 b29) b7
  have b43 : ¬ v 43 := u5x0 (d12920 v h) b76 b48 (neg2 b29) b7
  have b49 : v 49 := u6x0 (d12921 v h) b43 b82 b48 b35 b7
  have b50 : v 50 := u5x0 (d12925 v h) b76 b48 (neg2 b29) b7
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b89 : v 89 := u5x4 h.g47.c8182 (neg2 b50) b7 b35 b82
  have b91 : ¬ v 91 := u5x4 h.g47.c8183 (neg2 b50) b7 b35 b82
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  have b5 : v 5 := u4x0 h.g38.c7100 (neg2 b75) b40 (neg2 b89)
  have b62 : ¬ v 62 := u4x0 h.g40.c7334 b40 b76 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7127 (neg2 b75) b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7154 (neg2 b75) b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7181 (neg2 b75) b40 (neg2 b89)
  have b78 : ¬ v 78 := u4x2 (d11586 v h) (neg2 b50) b62 b7
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b83 : v 83 := u4x3 h.g30.c4926 (neg2 b63) b43 b76
  have b52 : ¬ v 52 := u5x2 h.g11.c2152 (neg2 b83) b20 b62 b69
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b56 : ¬ v 56 := u4x2 h.g26.c4453 (neg2 b83) b48 b69
  have b10 : v 10 := u4x0 h.g8.c1125 b52 b13 b14
  have b8 : v 8 := u5x1 h.g9.c1557 (neg2 b85) b56 b13 b14
  have b24 : v 24 := u4x0 h.g12.c2448 b52 b27 b28
  have b22 : v 22 := u5x1 h.g14.c2853 (neg2 b85) b56 b27 b28
  exact u4x4 h.g1.c149 (neg2 b8) (neg2 b22) (neg2 b10) (neg2 b24)

theorem d12927 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 63 ∨ v 70 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 49 ∨ ¬ v 6 ∨ ¬ v 89 ∨ v 82 ∨ ¬ v 76 ∨ v 48 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b12 : v 12 := u4x0 h.g38.c7127 (neg2 b75) b40 (neg2 b89)
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b47 : v 47 := u5x1 h.g40.c7370 (neg2 b63) (neg2 b75) b40 (neg2 b89)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u5x0 h.g43.c7797 b34 (neg2 b76) b82 b48
  exact u4x4 h.g9.c1314 (neg2 b76) b13 b54 b14

theorem d12928 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 50 ∨ v 82 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : v 49 := u5x4 h.g47.c8184 (neg2 b50) b7 b35 b82
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b91 : ¬ v 91 := u5x4 h.g47.c8183 (neg2 b50) b7 b35 b82
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b6 : v 6 := u4x1 h.g5.c675 (neg2 b76) (neg2 b50) b7
  have b89 : v 89 := u5x4 h.g47.c8182 (neg2 b50) b7 b35 b82
  have b78 : ¬ v 78 := u4x2 (d11586 v h) (neg2 b50) b62 b7
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b5 : v 5 := u4x0 h.g38.c7094 (neg2 b75) b78 (neg2 b89)
  have b70 : ¬ v 70 := u4x0 h.g45.c8040 b48 (neg2 b76) b84
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b40 : v 40 := u12x0 (d12927 v h) (neg2 b63) b70 (neg2 b5) (neg2 b75) (neg2 b49) (neg2 b6) (neg2 b89) b82 (neg2 b76) b48 (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  exact u4x4 h.g25.c4273 (neg2 b76) b48 b47 b68

theorem d12929 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 82 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b89 : v 89 := u5x4 h.g47.c8182 (neg2 b50) b7 b35 b82
  have b91 : ¬ v 91 := u5x4 h.g47.c8183 (neg2 b50) b7 b35 b82
  have b49 : v 49 := u5x4 h.g47.c8184 (neg2 b50) b7 b35 b82
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b62 : v 62 := u6x0 (d12928 v h) (neg2 b50) b82 b48 (neg2 b29) b7
  have b40 : v 40 := u4x1 h.g40.c7343 (neg2 b62) (neg2 b75) (neg2 b89)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b34 : v 34 := u4x2 h.g18.c3465 (neg2 b89) b33 b35
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b69 : ¬ v 69 := u5x0 h.g45.c8014 b41 (neg2 b76) (neg2 b83) b91
  exact u4x4 h.g26.c4462 (neg2 b83) b48 b47 b69

theorem d12930 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ v 56 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b34 : v 34 := u4x3 h.g17.c3330 (neg2 b84) b35 b33
  have b85 : v 85 := u4x3 h.g46.c8077 b7 b35 (neg2 b84)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b55 : ¬ v 55 := u4x0 h.g44.c7830 b41 (neg2 b76) b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  exact u4x4 h.g26.c4444 (neg2 b83) b48 b55 b69

theorem d12931 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 82 ∨ ¬ v 76 ∨ v 48 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  exact u4x4 h.g25.c4257 (neg2 b76) b48 b54 b49

theorem d12932 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 82 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b49 : v 49 := u5x0 (d12931 v h) b82 (neg2 b76) b48 b35
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  exact u6x6 (d12930 v h) b47 b33 b56 b48 (neg2 b29) b7

theorem d12936 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 40 ∨ v 70 ∨ v 82 ∨ v 48 ∨ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b89 : v 89 := u4x3 h.g47.c8290 (neg2 b54) b35 b82
  have b34 : v 34 := u4x1 h.g43.c7806 (neg2 b54) b82 b48
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  exact u4x4 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34) (neg2 b41)

theorem d12937 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 82 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 (d12929 v h) b82 b48 (neg2 b29) b7
  have b49 : v 49 := u5x0 (d12931 v h) b82 (neg2 b76) b48 b35
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b40 : ¬ v 40 := u5x0 (d12932 v h) b82 b48 (neg2 b29) b7
  have b54 : ¬ v 54 := u7x0 (d12936 v h) b40 b70 b82 b48 b35 (neg2 b29)
  have b6 : v 6 := u4x1 h.g5.c666 (neg2 b76) b54 b7
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b77 : ¬ v 77 := u8x0 (d12924 v h) b54 b90 (neg2 b41) b50 b48 (neg2 b29) b7
  have b33 : v 33 := u4x1 h.g41.c7513 (neg2 b68) b40 b91
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b5 : v 5 := u5x1 h.g40.c7387 (neg2 b64) b77 b40 b91
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b39 : ¬ v 39 := u7x0 (d12893 v h) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)
  exact u4x4 h.g37.c7027 (neg2 b68) b32 b39 b91

theorem d12938 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 (d12929 v h) b82 b48 (neg2 b29) b7
  have b49 : v 49 := u5x0 (d12931 v h) b82 (neg2 b76) b48 b35
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b40 : ¬ v 40 := u5x0 (d12932 v h) b82 b48 (neg2 b29) b7
  have b54 : ¬ v 54 := u7x0 (d12936 v h) b40 b70 b82 b48 b35 (neg2 b29)
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b41 : ¬ v 41 := u5x0 (d12937 v h) b82 b48 (neg2 b29) b7
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7830 b41 (neg2 b76) b48
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b13 : v 13 := u4x0 h.g42.c7614 (neg2 b76) b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b34 : v 34 := u5x1 h.g45.c7992 (neg2 b68) (neg2 b76) b41 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b8 : ¬ v 8 := u4x0 h.g1.c173 (neg2 b29) (neg2 b13) (neg2 b34)
  have b57 : ¬ v 57 := u5x0 h.g48.c8371 b7 b35 b83 b90
  have b21 : v 21 := u4x3 h.g10.c1740 b15 b50 b57
  have b14 : v 14 := u4x3 h.g8.c1092 b8 b50 b57
  exact u4x4 h.g1.c147 (neg2 b13) (neg2 b20) (neg2 b14) (neg2 b21)

theorem d12939 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 54 ∨ v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x1 h.g5.c666 (neg2 b76) b54 b7
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b55 : ¬ v 55 := u4x0 h.g44.c7830 b41 (neg2 b76) b48
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b34 : v 34 := u5x1 h.g45.c7992 (neg2 b68) (neg2 b76) b41 b48
  have b78 : ¬ v 78 := u5x0 h.g25.c4309 b43 b55 b48 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b57 : ¬ v 57 := u5x0 h.g48.c8371 b7 b35 b83 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b33 : v 33 := u8x0 (d11292 v h) b43 (neg2 b85) b35 b40 b41 b7 b70
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b64 : v 64 := u4x3 h.g10.c1756 b15 b19 b57
  exact u5x5 h.g40.c7387 (neg2 b64) b5 b77 b40 b91

theorem d12940 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 84 ∨ v 70 ∨ v 40 ∨ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : v 89 := u5x4 h.g47.c8185 (neg2 b50) b7 b35 (neg2 b84)
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  exact u4x4 h.g22.c3946 (neg2 b89) b40 (neg2 b62) b70

theorem d12941 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 54 ∨ v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b41 : v 41 := u6x0 (d12939 v h) b54 b40 b48 (neg2 b29) b7
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b50 : ¬ v 50 := u6x0 (d12940 v h) (neg2 b84) b70 b40 b35 b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b91 : ¬ v 91 := u4x3 h.g46.c8078 b7 b35 (neg2 b84)
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b82 : v 82 := u4x0 (d12938 v h) b48 (neg2 b29) b7
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b6 : v 6 := u4x1 h.g5.c666 (neg2 b76) b54 b7
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b57 : ¬ v 57 := u5x0 h.g48.c8374 b7 b35 (neg2 b84) b90
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b47 : v 47 := u4x1 h.g26.c4435 (neg2 b82) b48 b69
  have b26 : ¬ v 26 := u7x0 (d12906 v h) (neg2 b33) b50 b57 (neg2 b47) (neg2 b49) (neg2 b29)
  have b5 : v 5 := u5x1 h.g40.c7387 (neg2 b64) b77 b40 b91
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b62 : v 62 := u4x2 h.g14.c2782 (neg2 b82) b26 b69
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b39 : ¬ v 39 := u7x0 (d12893 v h) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)
  exact u5x5 h.g37.c6859 (neg2 b62) b39 b32 b83 b90

theorem d12942 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 54 ∨ v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b41 : v 41 := u6x0 (d12939 v h) b54 b40 b48 (neg2 b29) b7
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b90 : v 90 := u6x0 (d12941 v h) b54 b40 b48 (neg2 b29) b7
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b50 : ¬ v 50 := u6x0 (d12940 v h) (neg2 b84) b70 b40 b35 b7
  have b91 : ¬ v 91 := u4x3 h.g46.c8078 b7 b35 (neg2 b84)
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x1 h.g5.c666 (neg2 b76) b54 b7
  have b82 : v 82 := u4x0 (d12938 v h) b48 (neg2 b29) b7
  have b15 : ¬ v 15 := u4x0 h.g2.c279 (neg2 b36) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x0 h.g2.c294 (neg2 b41) (neg2 b21) (neg2 b42)
  have b66 : ¬ v 66 := u4x3 h.g10.c1745 b15 b50 b20
  have b19 : v 19 := u4x2 h.g12.c2356 (neg2 b90) b20 b70
  have b45 : v 45 := u4x0 h.g23.c4075 (neg2 b56) b48 b66
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b62 : ¬ v 62 := u4x2 h.g20.c3595 b38 b40 b66
  have b73 : ¬ v 73 := u4x2 h.g34.c6397 (neg2 b69) b38 b91
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b78 : ¬ v 78 := u4x2 h.g27.c4524 b15 b73 b43
  have b89 : v 89 := u4x3 h.g33.c6010 (neg2 b55) b38 b75
  have b26 : ¬ v 26 := u7x0 (d11145 v h) (neg2 b19) (neg2 b21) (neg2 b77) b54 (neg2 b6) (neg2 b5)
  have b39 : ¬ v 39 := u7x0 (d12893 v h) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)
  have b60 : ¬ v 60 := u4x2 h.g14.c2974 (neg2 b89) b26 b70
  exact u4x4 h.g20.c3611 b39 (neg2 b55) b60 (neg2 b69)

theorem d12943 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b82 : v 82 := u4x0 (d12938 v h) b48 (neg2 b29) b7
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b6 : v 6 := u4x1 h.g5.c666 (neg2 b76) b54 b7
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u6x0 (d12939 v h) b54 b40 b48 (neg2 b29) b7
  have b34 : ¬ v 34 := u4x2 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b41)
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b91 : ¬ v 91 := u4x3 h.g46.c8078 b7 b35 (neg2 b84)
  have b50 : ¬ v 50 := u6x0 (d12940 v h) (neg2 b84) b70 b40 b35 b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b21 : ¬ v 21 := u6x0 (d12942 v h) b54 b40 b48 (neg2 b29) b7
  have b57 : v 57 := u7x3 (d11144 v h) b21 b50 (neg2 b76) b54 (neg2 b41) (neg2 b36)
  have b5 : v 5 := u4x1 h.g6.c843 (neg2 b82) (neg2 b57) b7
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b32 : ¬ v 32 := u7x0 (d12745 v h) b91 (neg2 b33) (neg2 b5) b77 (neg2 b64) (neg2 b29)
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b39 : v 39 := u4x2 h.g37.c7027 (neg2 b68) b32 b91
  exact u7x7 (d12893 v h) (neg2 b39) (neg2 b6) b78 (neg2 b41) (neg2 b49) (neg2 b42) (neg2 b29)

theorem d12944 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 82 ∨ ¬ v 76 ∨ v 48 ∨ v 35 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b30 : v 30 := u4x0 h.g15.c3078 (neg2 b54) b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3321 b35 (neg2 b54) b34
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b47 : v 47 := u5x2 (d12161 v h) b48 (neg2 b76) b84 b34
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b72 : ¬ v 72 := u5x0 h.g20.c3673 b37 b40 b61 b68
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b10 : v 10 := u4x0 h.g33.c5823 b72 b38 b45
  have b11 : v 11 := u4x0 h.g35.c6471 b72 b39 b46
  exact u4x4 h.g1.c180 (neg2 b10) (neg2 b31) (neg2 b11) (neg2 b32)

theorem d12945 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 61 ∨ v 57 ∨ v 84 ∨ v 22 ∨ v 89 ∨ ¬ v 6 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 54 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b32 : v 32 := u4x1 h.g36.c6649 (neg2 b54) b39 b89
  have b50 : v 50 := u4x1 h.g12.c2387 b22 b57 (neg2 b67)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b77 : ¬ v 77 := u4x0 h.g6.c696 b7 (neg2 b50) b61
  have b71 : ¬ v 71 := u4x0 (d11615 v h) b61 (neg2 b50) b7
  have b85 : v 85 := u4x3 h.g34.c6442 b4 b71 b39
  exact u5x5 h.g30.c5033 (neg2 b67) b22 b77 b84 (neg2 b85)

theorem d12946 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b82 : v 82 := u4x0 (d12938 v h) b48 (neg2 b29) b7
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b54 : v 54 := u5x0 (d12943 v h) b40 b48 (neg2 b29) b7
  have b34 : v 34 := u8x0 (d12944 v h) (neg2 b54) b40 (neg2 b82) (neg2 b76) b48 b35 (neg2 b29)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b55 : ¬ v 55 := u4x0 h.g44.c7830 b41 (neg2 b76) b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8046 b48 (neg2 b76) b41
  have b6 : v 6 := u4x0 h.g42.c7587 (neg2 b76) b41 b48
  have b27 : v 27 := u4x0 h.g43.c7668 (neg2 b76) b41 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b84 : ¬ v 84 := u4x2 h.g47.c8293 (neg2 b54) b35 b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8371 b7 b35 b83 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b39 : v 39 := u12x0 (d12945 v h) b61 b57 b84 b22 b89 (neg2 b6) b41 (neg2 b34) (neg2 b54) b40 b7
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b60 : v 60 := u4x2 h.g16.c3125 b32 (neg2 b54) (neg2 b68)
  have b91 : v 91 := u4x3 h.g37.c7021 (neg2 b68) b32 b84
  have b78 : ¬ v 78 := u5x0 h.g13.c2659 b22 b55 (neg2 b60) b69
  exact u4x4 h.g46.c8075 b7 b35 b78 (neg2 b91)

theorem d12947 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b76 : v 76 := u4x0 (d12926 v h) b48 (neg2 b29) b7
  have b82 : v 82 := u4x0 (d12938 v h) b48 (neg2 b29) b7
  have b40 : v 40 := u4x0 (d12946 v h) b48 (neg2 b29) b7
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : v 34 := u4x2 h.g17.c3276 (neg2 b82) b33 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b55 : ¬ v 55 := u4x0 h.g44.c7830 b41 (neg2 b76) b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  have b47 : v 47 := u4x1 h.g26.c4435 (neg2 b82) b48 b69
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  exact u5x5 h.g25.c4311 (neg2 b78) b43 b55 b48 b49

theorem d12948 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x2 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b40)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b47 : v 47 := u5x1 h.g42.c7561 (neg2 b70) b33 b84 b91
  have b57 : ¬ v 57 := u5x0 h.g48.c8371 b7 b35 b83 b90
  have b43 : v 43 := u4x0 h.g22.c4007 b50 b57 (neg2 b70)
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d12949 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 34 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8371 b7 b35 b83 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b43 : v 43 := u4x0 h.g22.c4007 b50 b57 (neg2 b70)
  exact u5x5 (d12776 v h) (neg2 b32) b77 (neg2 b43) (neg2 b70) (neg2 b29)

theorem d12950 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 55 ∨ v 75 ∨ ¬ v 43 ∨ v 82 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b39 : ¬ v 39 := u4x3 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u5x5 h.g36.c6654 (neg2 b55) b39 b75 b82 b46

theorem d12951 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 34 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : v 33 := u5x0 (d12949 v h) b34 b82 (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b90 : ¬ v 90 := u6x0 (d10194 v h) b56 b34 (neg2 b29) (neg2 b36) b41
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u5x2 h.g17.c3280 (neg2 b83) b34 (neg2 b61) b69
  have b32 : ¬ v 32 := u6x0 (d12950 v h) (neg2 b55) b75 (neg2 b43) b82 (neg2 b29)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : v 39 := u4x2 h.g37.c6838 (neg2 b61) b32 b90
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d12952 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 54 ∨ v 43 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  exact u4x4 h.g5.c690 (neg2 b77) b7 b54 (neg2 b57)

theorem d12953 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 54 ∨ v 43 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : v 47 := u5x0 (d12952 v h) b54 b43 (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b89 : v 89 := u5x4 h.g47.c8182 (neg2 b50) b7 b35 b82
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  exact u4x4 h.g38.c7091 b5 b71 b40 (neg2 b89)

theorem d12954 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 34 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : ¬ v 43 := u5x0 (d12951 v h) b34 b82 (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b77 : ¬ v 77 := u6x0 (d12953 v h) b54 b43 b82 (neg2 b29) b7
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b90 : ¬ v 90 := u5x4 h.g44.c7832 (neg2 b55) b41 b34 b82
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b57 : ¬ v 57 := u5x0 h.g48.c8374 b7 b35 (neg2 b84) b90
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d12955 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 34 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b43 : ¬ v 43 := u5x0 (d12951 v h) b34 b82 (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b90 : ¬ v 90 := u5x4 h.g44.c7832 (neg2 b55) b41 b34 b82
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b57 : ¬ v 57 := u5x0 h.g48.c8374 b7 b35 (neg2 b84) b90
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d12956 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b43 : ¬ v 43 := u5x0 (d12951 v h) b34 b82 (neg2 b29) b7
  have b83 : ¬ v 83 := u5x0 (d12954 v h) b34 b82 (neg2 b29) b7
  have b77 : v 77 := u5x0 (d12955 v h) b34 b82 (neg2 b29) b7
  have b54 : v 54 := u6x1 (d12953 v h) (neg2 b77) b43 b82 (neg2 b29) b7
  have b90 : ¬ v 90 := u4x3 h.g43.c7805 (neg2 b54) b34 b82
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  have b57 : ¬ v 57 := u5x0 h.g48.c8362 b7 (neg2 b77) b83 b90
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d12957 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 89 ∨ ¬ v 54 ∨ ¬ v 77 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  exact u5x5 h.g18.c3453 (neg2 b89) b33 (neg2 b54) (neg2 b61) b35

theorem d12958 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b34 : v 34 := u4x0 (d12956 v h) b82 (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b54 : v 54 := u6x1 (d12953 v h) (neg2 b77) b43 b82 (neg2 b29) b7
  have b89 : v 89 := u4x3 h.g47.c8290 (neg2 b54) b35 b82
  have b57 : v 57 := u7x0 (d12957 v h) (neg2 b89) (neg2 b54) (neg2 b77) (neg2 b34) (neg2 b29) b7
  have b5 : v 5 := u4x2 h.g6.c708 (neg2 b77) b7 (neg2 b57)
  have b50 : ¬ v 50 := u4x2 h.g6.c699 (neg2 b77) b7 (neg2 b57)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b71 : ¬ v 71 := u6x0 (d11328 v h) (neg2 b54) b47 b43 b35 (neg2 b70)
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b56 : ¬ v 56 := u4x0 h.g28.c4737 b43 b75 b82
  exact u4x4 (d11558 v h) (neg2 b85) b56 b7 b6

theorem d12959 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b34 : v 34 := u4x0 (d12956 v h) b82 (neg2 b29) b7
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u4x0 (d12958 v h) b82 (neg2 b29) b7
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b62 : v 62 := u6x1 (d10284 v h) (neg2 b34) (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b6 : v 6 := u10x5 (d10208 v h) (neg2 b62) b43 b33 (neg2 b29) b40 (neg2 b36) b41 b7 (neg2 b70)
  have b89 : ¬ v 89 := u4x3 h.g40.c7352 (neg2 b62) b40 b33
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b57 : ¬ v 57 := u5x3 h.g7.c895 (neg2 b84) b7 b5 b69
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d12960 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b82 : v 82 := u3x0 (d12959 v h) (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b62 : v 62 := u6x1 (d10284 v h) (neg2 b34) (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u6x1 (d12898 v h) b33 b91 (neg2 b82) b40 b35
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b89 : ¬ v 89 := u5x4 h.g40.c7349 (neg2 b62) b40 b33 (neg2 b82)
  have b50 : ¬ v 50 := u5x0 h.g46.c8167 b7 b75 (neg2 b84) b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7820 b41 b75 (neg2 b90)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  exact u5x5 h.g7.c877 (neg2 b84) b7 b55 (neg2 b57) b69

theorem d12961 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b82 : v 82 := u3x0 (d12959 v h) (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  exact u10x10 (d10208 v h) (neg2 b62) b43 b33 (neg2 b29) b40 b6 (neg2 b36) b41 b7 (neg2 b70)

theorem d12962 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b77 : v 77 := u4x0 (d12960 v h) (neg2 b34) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34)
  have b82 : v 82 := u3x0 (d12959 v h) (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b5 : v 5 := u4x1 h.g6.c843 (neg2 b82) (neg2 b57) b7
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  have b50 : ¬ v 50 := u4x2 h.g6.c699 (neg2 b77) b7 (neg2 b57)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b47 : ¬ v 47 := u5x0 (d12961 v h) (neg2 b5) (neg2 b34) (neg2 b29) b7
  have b75 : ¬ v 75 := u4x2 h.g42.c7557 (neg2 b70) b47 (neg2 b82)
  have b33 : v 33 := u4x2 h.g42.c7566 (neg2 b70) b47 (neg2 b82)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  have b71 : ¬ v 71 := u6x0 (d11328 v h) (neg2 b54) b47 b43 b35 (neg2 b70)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b83 : v 83 := u5x3 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b90
  have b84 : ¬ v 84 := u5x3 h.g48.c8374 (neg2 b57) b7 b35 b90
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b55 : v 55 := u5x2 h.g6.c852 (neg2 b83) b6 (neg2 b57) b7
  exact u5x5 (d12738 v h) (neg2 b30) (neg2 b32) b75 (neg2 b55) (neg2 b29)

theorem d12963 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b82 : v 82 := u3x0 (d12959 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b77 : v 77 := u4x0 (d12960 v h) (neg2 b34) (neg2 b29) b7
  have b57 : ¬ v 57 := u4x0 (d12962 v h) (neg2 b34) (neg2 b29) b7
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  exact u4x4 h.g17.c3273 (neg2 b82) b33 (neg2 b61) b35

theorem d12964 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 57 ∨ v 43 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u3x0 (d12963 v h) (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b82 : v 82 := u3x0 (d12959 v h) (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b6 : v 6 := u4x3 h.g6.c702 (neg2 b77) b7 (neg2 b50)
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b54 : ¬ v 54 := u5x3 (d9221 v h) b35 (neg2 b61) b90 b34
  have b55 : v 55 := u5x2 h.g17.c3282 (neg2 b83) b34 (neg2 b61) b35
  have b84 : ¬ v 84 := u4x2 h.g48.c8482 (neg2 b61) b35 b90
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b75 : ¬ v 75 := u5x0 h.g20.c3739 b40 b54 (neg2 b62) b68
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7088 b5 b71 (neg2 b82)
  have b78 : ¬ v 78 := u4x3 (d11724 v h) b75 (neg2 b50) (neg2 b85)
  have b41 : v 41 := u4x1 h.g44.c7837 (neg2 b55) b34 b89
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d12965 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 43 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u3x0 (d12963 v h) (neg2 b29) b7
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b77 : ¬ v 77 := u5x0 (d12964 v h) b57 b43 (neg2 b29) b7
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b68 : v 68 := u5x4 h.g21.c3763 (neg2 b76) b41 b54 b61
  exact u4x4 h.g45.c7999 (neg2 b68) b34 b41 b91

theorem d12966 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 43 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b57 : v 57 := u4x0 (d12965 v h) b43 (neg2 b29) b7
  have b34 : ¬ v 34 := u3x0 (d12963 v h) (neg2 b29) b7
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b90 : v 90 := u5x4 h.g48.c8374 (neg2 b57) b7 b35 (neg2 b84)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  exact u4x4 h.g44.c7838 (neg2 b55) b41 b34 (neg2 b90)

theorem d12967 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : ¬ v 34 := u3x0 (d12963 v h) (neg2 b29) b7
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b57 : v 57 := u4x0 (d12965 v h) b43 (neg2 b29) b7
  have b77 : v 77 := u4x0 (d12966 v h) b43 (neg2 b29) b7
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  have b83 : ¬ v 83 := u4x0 h.g17.c3294 b34 (neg2 b54) b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  exact u5x5 h.g48.c8371 (neg2 b57) b7 b35 b83 b90

theorem d12968 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d12874 v h) (neg2 b29) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b42)
  have b48 : v 48 := u3x0 (d12947 v h) (neg2 b29) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x0 (d12948 v h) (neg2 b29) b7
  have b82 : v 82 := u3x0 (d12959 v h) (neg2 b29) b7
  have b34 : ¬ v 34 := u3x0 (d12963 v h) (neg2 b29) b7
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b43 : v 43 := u3x0 (d12967 v h) (neg2 b29) b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b84 : ¬ v 84 := u4x2 h.g46.c8079 b7 b35 b49
  have b75 : ¬ v 75 := u4x2 h.g42.c7557 (neg2 b70) b47 (neg2 b82)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b90 : ¬ v 90 := u5x4 h.g45.c7991 (neg2 b68) b34 (neg2 b76) b41
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b46 : ¬ v 46 := u6x0 (d10784 v h) (neg2 b62) (neg2 b29) b90 (neg2 b36) (neg2 b43)
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b39 : v 39 := u4x3 h.g36.c6687 (neg2 b56) b46 b75
  have b32 : v 32 := u4x2 h.g38.c7077 (neg2 b70) b46 b84
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d12969 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 84 ∨ ¬ v 48 ∨ ¬ v 70 ∨ v 90 ∨ ¬ v 50 ∨ v 54 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b6 : v 6 := u4x2 (d11674 v h) (neg2 b50) (neg2 b78) b7
  have b85 : ¬ v 85 := u4x1 (d11534 v h) (neg2 b78) (neg2 b50) b29
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b71 : ¬ v 71 := u4x1 (d11613 v h) b61 b7 b54
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d12970 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 48 ∨ ¬ v 70 ∨ v 90 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b78 : ¬ v 78 := u9x0 (d12969 v h) b84 (neg2 b48) (neg2 b70) b90 (neg2 b50) b54 (neg2 b43) b7
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b47 : v 47 := u8x3 (d11443 v h) b35 b42 b29 b90 (neg2 b85) b34 (neg2 b70)
  exact u6x6 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) (neg2 b47) b84 b42

theorem d12971 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 90 ∨ ¬ v 50 ∨ v 35 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : v 49 := u4x3 h.g46.c8079 b7 b35 (neg2 b84)
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  exact u4x4 h.g49.c8512 (neg2 b62) b42 b35 b90

theorem d12972 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 90 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b84 : ¬ v 84 := u6x0 (d12971 v h) b90 (neg2 b50) b35 (neg2 b43) b7
  have b48 : v 48 := u4x1 h.g45.c8049 (neg2 b70) b34 b84
  exact u8x8 (d12970 v h) b84 (neg2 b48) (neg2 b70) b90 b35 (neg2 b43) b34 b7

theorem d12973 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 90 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d12972 v h) b90 b35 (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b84 : ¬ v 84 := u6x0 (d12971 v h) b90 (neg2 b50) b35 (neg2 b43) b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b33 : v 33 := u4x1 h.g15.c3060 b29 b34 b35
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b78 : ¬ v 78 := u4x0 (d11534 v h) (neg2 b85) (neg2 b50) b29
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b47 : v 47 := u5x1 h.g40.c7358 (neg2 b63) b76 (neg2 b82) (neg2 b89)
  have b40 : ¬ v 40 := u6x2 (d12590 v h) (neg2 b41) b78 (neg2 b5) (neg2 b33) b48
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b88 : v 88 := u6x4 (d9966 v h) (neg2 b49) (neg2 b33) (neg2 b26) b42 (neg2 b47)
  exact u4x4 h.g35.c6461 b4 b32 b39 (neg2 b88)

theorem d12974 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b70 : ¬ v 70 := u6x0 (d12972 v h) b90 b35 (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b49 : ¬ v 49 := u6x0 (d12973 v h) b90 b35 (neg2 b43) b34 b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  exact u4x4 h.g22.c3946 (neg2 b89) b40 (neg2 b62) b70

theorem d12975 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 83 ∨ ¬ v 82 ∨ v 70 ∨ ¬ v 50 ∨ v 35 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  exact u4x4 h.g22.c3943 (neg2 b89) b40 b63 b70

theorem d12976 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b90 : v 90 := u5x0 (d12974 v h) b35 (neg2 b43) b34 b7
  have b6 : v 6 := u4x1 h.g8.c1053 (neg2 b90) (neg2 b50) b7
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b33 : v 33 := u4x1 h.g15.c3060 b29 b34 b35
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b41 : v 41 := u5x3 h.g44.c7865 (neg2 b56) b48 b34 (neg2 b90)
  have b82 : v 82 := u5x3 h.g44.c7859 (neg2 b56) b48 b34 (neg2 b90)
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b49 : v 49 := u8x0 (d12975 v h) b83 (neg2 b82) b70 (neg2 b50) b35 (neg2 b43) b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b78 : ¬ v 78 := u4x0 (d11534 v h) (neg2 b85) (neg2 b50) b29
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b61 : ¬ v 61 := u4x0 h.g29.c4889 b29 b83 (neg2 b85)
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b71 : ¬ v 71 := u4x1 (d11613 v h) b61 b7 b54
  have b5 : v 5 := u4x0 h.g38.c7088 b71 (neg2 b82) (neg2 b89)
  have b40 : ¬ v 40 := u6x2 (d12590 v h) (neg2 b41) b78 (neg2 b5) (neg2 b33) b48
  have b69 : ¬ v 69 := u5x0 h.g41.c7520 b40 b77 (neg2 b82) (neg2 b89)
  have b84 : ¬ v 84 := u6x1 (d12940 v h) (neg2 b50) b70 b40 b35 b7
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b47 : v 47 := u4x1 h.g26.c4435 (neg2 b82) b48 b69
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b68 : ¬ v 68 := u4x0 h.g45.c7994 b34 b84 (neg2 b90)
  have b76 : ¬ v 76 := u9x3 (d11143 v h) b68 (neg2 b82) b62 (neg2 b63) b54 (neg2 b6) (neg2 b49) (neg2 b5)
  have b88 : v 88 := u6x4 (d9966 v h) (neg2 b49) (neg2 b33) (neg2 b26) b42 (neg2 b47)
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b4 : v 4 := u4x0 h.g34.c6437 b71 b78 (neg2 b88)
  exact u4x4 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5) (neg2 b47)

theorem d12977 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : v 70 := u5x0 (d12976 v h) b35 (neg2 b43) b34 b7
  have b90 : v 90 := u5x0 (d12974 v h) b35 (neg2 b43) b34 b7
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b45 : v 45 := u4x0 h.g23.c4076 (neg2 b56) b48 (neg2 b70)
  have b49 : v 49 := u4x1 h.g26.c4482 (neg2 b84) (neg2 b56) b48
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  exact u4x4 h.g19.c3588 b38 (neg2 b55) (neg2 b62) b42

theorem d12978 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b90 : v 90 := u5x0 (d12974 v h) b35 (neg2 b43) b34 b7
  have b70 : v 70 := u5x0 (d12976 v h) b35 (neg2 b43) b34 b7
  have b48 : v 48 := u5x0 (d12977 v h) b35 (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b55 : ¬ v 55 := u4x0 h.g44.c7838 b41 b34 (neg2 b90)
  have b78 : ¬ v 78 := u5x0 h.g16.c3150 b29 b55 b34 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b47 : v 47 := u8x3 (d11375 v h) b42 b29 b41 (neg2 b85) b7 b35 (neg2 b70)
  exact u6x6 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) (neg2 b47) b84 b42

theorem d12979 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 42 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b47 : ¬ v 47 := u6x3 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) b84 b42
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b85 : v 85 := u4x3 h.g46.c8071 b7 (neg2 b77) b42
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b64 : ¬ v 64 := u4x3 (d11712 v h) (neg2 b85) b29 b84
  exact u4x4 h.g15.c3049 b29 (neg2 b54) b34 b64

theorem d12980 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 85 ∨ v 47 ∨ ¬ v 84 ∨ v 42 ∨ v 41 ∨ ¬ v 70 ∨ v 34 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b77 : v 77 := u4x2 h.g41.c7548 (neg2 b70) b47 (neg2 b82)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  exact u5x5 h.g48.c8500 (neg2 b62) b42 (neg2 b77) (neg2 b84) b90

theorem d12981 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 78 ∨ ¬ v 40 ∨ ¬ v 84 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b32 : v 32 := u4x1 h.g35.c6456 b4 b78 b46
  exact u4x4 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32) (neg2 b39)

theorem d12982 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b84 : v 84 := u7x0 (d12979 v h) b42 (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : ¬ v 54 := u9x0 (d12980 v h) (neg2 b85) b47 (neg2 b84) b42 b41 (neg2 b70) b34 b29
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b40 : v 40 := u4x3 h.g41.c7551 (neg2 b70) b47 b77
  have b50 : ¬ v 50 := u4x3 (d11717 v h) (neg2 b85) b29 b82
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b78 : ¬ v 78 := u4x1 (d11591 v h) (neg2 b64) b77 (neg2 b85)
  have b62 : v 62 := u8x0 (d12981 v h) b78 (neg2 b40) (neg2 b84) b42 b41 (neg2 b43) b7
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  have b55 : ¬ v 55 := u5x2 h.g22.c3966 (neg2 b90) b41 (neg2 b62) b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8027 b41 b34 (neg2 b90)
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b57 : ¬ v 57 := u5x3 h.g7.c877 (neg2 b84) b7 b55 b69
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b14 : ¬ v 14 := u4x2 h.g2.c231 (neg2 b13) (neg2 b48) (neg2 b49)
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d12983 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 60 ∨ v 82 ∨ ¬ v 71 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g43.c7805 b34 b82 (neg2 b90)
  have b68 : ¬ v 68 := u4x0 h.g45.c8000 b34 b41 (neg2 b90)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b22 : v 22 := u5x1 h.g12.c2470 (neg2 b71) b54 (neg2 b60) b68
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d12984 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 90 ∨ ¬ v 40 ∨ ¬ v 71 ∨ ¬ v 84 ∨ v 42 ∨ v 41 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b61 : v 61 := u4x0 (d11613 v h) (neg2 b71) b7 b54
  have b62 : ¬ v 62 := u5x0 h.g48.c8491 b42 b76 (neg2 b84) b90
  have b78 : ¬ v 78 := u5x3 h.g29.c4873 (neg2 b61) b29 b76 b90
  exact u8x8 (d12981 v h) b62 b78 (neg2 b40) (neg2 b84) b42 b41 (neg2 b43) b7

theorem d12985 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 57 ∨ v 50 ∨ ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b14 : ¬ v 14 := u4x2 h.g2.c231 (neg2 b13) (neg2 b48) (neg2 b49)
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d12986 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b84 : v 84 := u7x0 (d12979 v h) b42 (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : ¬ v 85 := u8x0 (d12982 v h) b47 (neg2 b49) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b40 : v 40 := u4x3 h.g41.c7551 (neg2 b70) b47 b77
  have b46 : ¬ v 46 := u8x0 (d11157 v h) (neg2 b36) b85 (neg2 b6) (neg2 b43) (neg2 b35) (neg2 b49) (neg2 b48)
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b81 : ¬ v 81 := u4x3 h.g38.c7062 (neg2 b70) b46 b77
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b63 : ¬ v 63 := u4x2 h.g24.c4109 b46 b47 (neg2 b70)
  have b90 : ¬ v 90 := u7x0 (d12983 v h) (neg2 b60) b82 (neg2 b71) (neg2 b48) (neg2 b43) b34
  have b54 : v 54 := u9x0 (d12984 v h) b90 (neg2 b40) (neg2 b71) (neg2 b84) b42 b41 (neg2 b43) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b32 : v 32 := u4x1 h.g36.c6645 (neg2 b54) b82 b46
  have b5 : v 5 := u4x1 h.g8.c1029 (neg2 b89) b63 b7
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b26 : v 26 := u4x0 h.g39.c7184 b33 b81 (neg2 b89)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b78 : ¬ v 78 := u5x3 h.g29.c4864 (neg2 b60) b22 b29 b90
  have b83 : v 83 := u5x3 h.g29.c4861 (neg2 b60) b22 b29 b90
  have b88 : v 88 := u4x3 h.g27.c4555 b22 (neg2 b71) b81
  have b53 : ¬ v 53 := u5x2 h.g12.c2482 (neg2 b71) b22 b27 b68
  have b55 : ¬ v 55 := u9x0 (d11000 v h) b78 (neg2 b40) b41 (neg2 b43) b42 b85 (neg2 b36) (neg2 b5)
  have b62 : v 62 := u8x0 (d12981 v h) b78 (neg2 b40) (neg2 b84) b42 b41 (neg2 b43) b7
  have b50 : ¬ v 50 := u5x2 h.g7.c993 (neg2 b88) b4 b63 b7
  have b57 : ¬ v 57 := u4x2 h.g4.c501 b4 b53 b7
  have b28 : v 28 := u4x3 h.g14.c2799 (neg2 b83) b27 b55
  have b76 : v 76 := u4x2 h.g48.c8494 (neg2 b62) b42 b90
  have b13 : ¬ v 13 := u6x0 (d12985 v h) b57 b50 (neg2 b49) (neg2 b48) (neg2 b43)
  have b14 : v 14 := u4x1 h.g9.c1530 (neg2 b84) b55 b13
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  exact u4x4 h.g1.c167 (neg2 b12) (neg2 b26) (neg2 b14) (neg2 b28)

theorem d12987 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b84 : v 84 := u7x0 (d12979 v h) b42 (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b47 : v 47 := u7x0 (d12986 v h) (neg2 b49) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b55 : ¬ v 55 := u5x2 (d12773 v h) b41 b40 b34 b42
  have b62 : ¬ v 62 := u4x2 (d12812 v h) b41 b40 b42
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  exact u5x5 h.g7.c875 (neg2 b84) b7 b55 b62 (neg2 b64)

theorem d12988 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 37 ∨ ¬ v 30 ∨ v 78 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : ¬ v 31 := u4x2 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b38)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d12989 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 78 ∨ ¬ v 6 ∨ v 85 ∨ v 68 ∨ ¬ v 76 ∨ ¬ v 5 ∨ ¬ v 40 ∨ v 77 ∨ ¬ v 71 ∨ ¬ v 84 ∨ v 42 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 35 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b86 : v 86 := u4x3 h.g42.c7612 b13 (neg2 b76) b41
  have b51 : ¬ v 51 := u4x2 h.g9.c1321 (neg2 b76) b13 b68
  have b14 : v 14 := u4x1 h.g9.c1530 (neg2 b84) b55 b13
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b30 : v 30 := u4x1 h.g32.c5348 (neg2 b54) b82 (neg2 b86)
  have b37 : v 37 := u4x0 h.g19.c3555 b51 b41 b42
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b44 : ¬ v 44 := u4x3 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b58 : v 58 := u4x2 h.g23.c4052 b44 b47 (neg2 b70)
  have b79 : ¬ v 79 := u4x3 h.g32.c5766 (neg2 b70) b44 b77
  have b72 : ¬ v 72 := u4x1 h.g31.c5151 b2 b78 b44
  have b83 : v 83 := u5x3 h.g29.c4798 (neg2 b58) b8 (neg2 b71) b90
  have b69 : v 69 := u5x4 h.g9.c1498 (neg2 b83) b13 b55 (neg2 b58)
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b11 : ¬ v 11 := u4x0 h.g1.c186 (neg2 b32) (neg2 b14) (neg2 b35)
  have b88 : ¬ v 88 := u4x3 h.g35.c6464 b11 b72 b79
  have b27 : v 27 := u4x0 h.g43.c7666 (neg2 b76) b41 b88
  have b38 : ¬ v 38 := u7x0 (d12988 v h) (neg2 b37) (neg2 b30) b78 b85 (neg2 b5) (neg2 b40)
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b24 : v 24 := u4x0 h.g33.c5848 b74 b38 b88
  exact u4x4 h.g3.c371 (neg2 b24) (neg2 b45) (neg2 b27) (neg2 b48)

end Cached8101.SevenCore
