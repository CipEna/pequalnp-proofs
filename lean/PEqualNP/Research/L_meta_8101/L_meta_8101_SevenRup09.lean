import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup08

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11301 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 ∨ v 47 ∨ v 85 ∨ v 55 ∨ v 54 ∨ v 34 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b61 : v 61 := u5x3 h.g4.c525 (neg2 b71) b1 b54 b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  exact u4x4 h.g17.c3283 (neg2 b83) b34 b55 b69

theorem d11302 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u3x0 (d11299 v h) b70 (neg2 b48)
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
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b43 : ¬ v 43 := u10x0 (d11300 v h) b85 (neg2 b35) b34 b40 b41 (neg2 b42) b7 (neg2 b49) b70
  have b29 : v 29 := u9x0 (d11301 v h) b43 b47 b85 b55 b54 b34 b40 b7
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b71 : ¬ v 71 := u5x2 h.g30.c4968 (neg2 b64) b1 b36 b43
  have b77 : v 77 := u5x2 h.g30.c4959 (neg2 b64) b1 b36 b43
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b32 : v 32 := u4x1 h.g36.c6832 (neg2 b61) b83 b90
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  exact u7x7 (d10749 v h) (neg2 b32) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)

theorem d11303 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 82 ∨ v 47 ∨ v 78 ∨ v 54 ∨ v 34 ∨ v 40 ∨ v 41 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u5x0 h.g4.c525 b1 b54 b61 b7
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  have b62 : v 62 := u4x2 h.g26.c4429 (neg2 b82) b47 b69
  have b76 : ¬ v 76 := u5x0 h.g21.c3781 b41 b40 b61 b68
  exact u4x4 h.g40.c7335 (neg2 b62) b40 b76 b47

theorem d11304 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b49 : v 49 := u3x0 (d10986 v h) b70 (neg2 b48)
  have b7 : ¬ v 7 := u3x0 (d11096 v h) b70 (neg2 b48)
  have b42 : v 42 := u3x0 (d11225 v h) b70 (neg2 b48)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u3x0 (d11290 v h) b70 (neg2 b48)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b34 : ¬ v 34 := u3x0 (d11297 v h) b70 (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b35 : v 35 := u3x0 (d11299 v h) b70 (neg2 b48)
  have b85 : v 85 := u3x0 (d11302 v h) b70 (neg2 b48)
  have b36 : v 36 := u5x1 h.g22.c3841 (neg2 b85) b40 b41 b70
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c384 (neg2 b36) (neg2 b35) (neg2 b42)
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b56 : v 56 := u5x2 h.g17.c3337 (neg2 b85) b29 b34 b70
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b61 : v 61 := u9x0 (d11303 v h) (neg2 b82) b47 b78 b54 b34 b40 b41 b7
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  exact u4x4 h.g45.c8066 b7 (neg2 b77) b78 (neg2 b91)

theorem d11305 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 49 ∨ ¬ v 36 ∨ ¬ v 43 ∨ v 85 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d11306 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 33 ∨ v 73 ∨ v 45 ∨ ¬ v 89 ∨ v 42 ∨ v 75 ∨ v 47 ∨ ¬ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : v 82 := u4x3 h.g33.c6033 (neg2 b56) b45 b75
  have b80 : ¬ v 80 := u4x3 h.g33.c6036 (neg2 b56) b45 b75
  have b77 : v 77 := u5x2 h.g41.c7547 (neg2 b70) b47 (neg2 b82) (neg2 b89)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  have b90 : ¬ v 90 := u6x5 (d8596 v h) b73 (neg2 b34) (neg2 b33) b80 (neg2 b89)
  exact u4x4 h.g48.c8503 (neg2 b62) b42 (neg2 b77) b90

theorem d11307 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 36 ∨ ¬ v 54 ∨ v 47 ∨ ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g15.c3048 b29 (neg2 b54) b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b45 : ¬ v 45 := u8x0 (d11305 v h) (neg2 b49) (neg2 b36) (neg2 b43) b85 (neg2 b7) (neg2 b34) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4082 b45 b47 (neg2 b70)
  have b73 : ¬ v 73 := u5x0 h.g24.c4187 b45 b47 b61 (neg2 b70)
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  have b56 : ¬ v 56 := u10x0 (d11306 v h) (neg2 b33) b73 b45 (neg2 b89) b42 b75 b47 (neg2 b34) (neg2 b70)
  have b90 : ¬ v 90 := u5x0 h.g22.c3954 b41 b56 b63 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b21 : v 21 := u5x1 h.g48.c8413 (neg2 b59) b76 b42 b90
  have b84 : ¬ v 84 := u4x0 h.g17.c3315 b35 (neg2 b54) b62
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c315 (neg2 b48) (neg2 b21) (neg2 b49)
  have b64 : ¬ v 64 := u5x0 h.g30.c4969 b1 b29 b84 b91
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b50 : v 50 := u4x1 h.g10.c1744 b15 b20 b64
  exact u5x5 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6 b68

theorem d11308 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 61 ∨ ¬ v 54 ∨ v 47 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b77 : ¬ v 77 := u5x0 h.g25.c4295 b49 b47 b61 (neg2 b70)
  exact u4x4 h.g41.c7548 (neg2 b70) b47 b77 (neg2 b82)

theorem d11309 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 47 ∨ ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3048 b29 (neg2 b54) b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b49 : v 49 := u6x0 (d11308 v h) b61 (neg2 b54) b47 b35 (neg2 b70)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b36 : ¬ v 36 := u11x1 (d11307 v h) (neg2 b49) (neg2 b54) b47 (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b50 : ¬ v 50 := u5x0 h.g43.c7685 b6 b75 b41 (neg2 b90)
  have b5 : v 5 := u7x6 (d10475 v h) b50 (neg2 b71) b41 b35 b36 b29
  have b42 : v 42 := u4x3 h.g19.c3528 b36 b50 b41
  exact u4x4 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7) (neg2 b42)

theorem d11310 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 80 ∨ v 64 ∨ ¬ v 59 ∨ v 63 ∨ v 6 ∨ ¬ v 36 ∨ v 54 ∨ v 47 ∨ v 29 ∨ v 41 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b19 : v 19 := u4x0 h.g39.c7158 b33 b80 b47
  have b75 : ¬ v 75 := u5x0 h.g24.c4223 b47 b54 b61 (neg2 b70)
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b36) (neg2 b19) (neg2 b40)
  exact u4x4 h.g10.c1741 b15 b50 (neg2 b59) b64

theorem d11311 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 36 ∨ v 47 ∨ ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u10x0 (d11309 v h) b47 (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b45 : ¬ v 45 := u8x0 (d11305 v h) (neg2 b49) (neg2 b36) (neg2 b43) b85 (neg2 b7) (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b63 : ¬ v 63 := u4x2 h.g23.c4082 b45 b47 (neg2 b70)
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b64 : ¬ v 64 := u5x4 h.g4.c530 (neg2 b71) b1 b54 b6
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b38 : v 38 := u4x3 h.g34.c6417 (neg2 b70) b45 b77
  have b80 : ¬ v 80 := u4x3 h.g34.c6414 (neg2 b70) b45 b77
  have b33 : v 33 := u14x0 (d11310 v h) b80 b64 (neg2 b59) b63 b6 (neg2 b36) b54 b47 b29 b41 b35 (neg2 b40) (neg2 b70)
  have b31 : ¬ v 31 := u4x0 h.g3.c391 (neg2 b38) (neg2 b33) (neg2 b40)
  have b56 : ¬ v 56 := u4x0 h.g33.c6051 b45 b31 b82
  have b90 : ¬ v 90 := u5x0 h.g22.c3954 b41 b56 b63 b42
  have b87 : ¬ v 87 := u5x0 h.g18.c3387 b31 b56 b63 b35
  have b21 : v 21 := u5x1 h.g48.c8413 (neg2 b59) b76 b42 b90
  have b15 : v 15 := u4x0 h.g27.c4528 (neg2 b71) b80 b87
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d11312 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 49 ∨ v 54 ∨ v 47 ∨ v 41 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : ¬ v 84 := u5x3 (d9761 v h) b49 b35 b42 (neg2 b70)
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  exact u4x4 h.g41.c7545 (neg2 b70) b47 b77 b84

theorem d11313 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ v 49 ∨ v 47 ∨ v 29 ∨ v 85 ∨ v 41 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b69 : v 69 := u5x4 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57)
  have b90 : v 90 := u5x4 h.g29.c4783 (neg2 b57) b1 b29 (neg2 b78)
  exact u4x4 h.g22.c3959 (neg2 b90) b41 b56 (neg2 b69)

theorem d11314 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 69 ∨ v 26 ∨ v 22 ∨ v 5 ∨ v 47 ∨ v 85 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b57 : v 57 := u4x2 h.g12.c2404 b22 b26 b64
  exact u5x5 h.g39.c7194 (neg2 b57) b5 b76 b83 b47

theorem d11315 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 36 ∨ v 47 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b22 : ¬ v 22 := u4x0 h.g3.c342 (neg2 b36) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b6 : v 6 := u8x0 (d11314 v h) b69 b26 b22 b5 b47 b85 b41
  have b71 : ¬ v 71 := u9x2 (d10421 v h) (neg2 b84) (neg2 b6) (neg2 b7) b35 (neg2 b42) b49 (neg2 b36) b5
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  exact u5x5 h.g13.c2680 (neg2 b78) b22 b26 b27 b69

theorem d11316 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 84 ∨ ¬ v 61 ∨ ¬ v 42 ∨ v 49 ∨ v 47 ∨ v 29 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b83 : v 83 := u6x3 (d10765 v h) (neg2 b61) b47 (neg2 b40) (neg2 b42) b49
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u9x0 (d11313 v h) b5 b49 b47 b29 b85 b41 b35 (neg2 b70)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b90 : ¬ v 90 := u5x4 h.g43.c7682 (neg2 b50) b6 b75 (neg2 b83)
  have b78 : ¬ v 78 := u5x3 h.g29.c4873 (neg2 b61) b29 b76 b90
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b56 : v 56 := u4x2 h.g19.c3498 (neg2 b91) b35 (neg2 b61)
  have b82 : v 82 := u5x3 h.g47.c8327 (neg2 b56) b49 b75 (neg2 b91)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c394 (neg2 b39) (neg2 b33) (neg2 b40)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d11317 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 47 ∨ ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b54 : ¬ v 54 := u10x0 (d11309 v h) b47 (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u11x0 (d11311 v h) (neg2 b36) b47 (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u7x0 (d11312 v h) b49 b54 b47 b41 b35 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u9x0 (d11313 v h) b5 b49 b47 b29 b85 b41 b35 (neg2 b70)
  have b77 : v 77 := u11x0 (d11315 v h) (neg2 b42) b49 (neg2 b36) b47 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b6 : v 6 := u13x0 (d11316 v h) b84 (neg2 b61) (neg2 b42) b49 b47 b29 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b31 : v 31 := u4x2 h.g34.c6429 (neg2 b70) b45 b84
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  have b3 : ¬ v 3 := u4x0 h.g0.c77 (neg2 b31) (neg2 b6) (neg2 b34)
  exact u5x5 h.g33.c5877 (neg2 b50) b3 b75 b38 b45

theorem d11318 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 36 ∨ v 54 ∨ v 47 ∨ v 29 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g4.c529 (neg2 b71) b1 b54 b6
  have b42 : v 42 := u5x4 h.g20.c3636 (neg2 b71) b36 b54 b41
  have b69 : ¬ v 69 := u5x4 h.g20.c3635 (neg2 b71) b36 b54 b41
  have b91 : v 91 := u4x3 h.g31.c5083 (neg2 b68) b29 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b78 : ¬ v 78 := u5x0 h.g6.c736 b1 b5 b6 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b56 : v 56 := u4x2 h.g18.c3495 (neg2 b91) b35 b63
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d11319 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ v 49 ∨ v 36 ∨ v 54 ∨ v 29 ∨ v 85 ∨ v 41 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b69 : ¬ v 69 := u5x4 h.g20.c3635 (neg2 b71) b36 b54 b41
  have b91 : v 91 := u4x3 h.g31.c5083 (neg2 b68) b29 b36
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b63 : ¬ v 63 := u5x0 h.g49.c8534 b49 b35 b83 (neg2 b91)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  exact u4x4 h.g18.c3495 (neg2 b91) b35 b56 b63

theorem d11320 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 54 ∨ v 47 ∨ ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7548 (neg2 b70) b47 (neg2 b82)
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b69 : ¬ v 69 := u5x4 h.g20.c3635 (neg2 b71) b36 b54 b41
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b83 : v 83 := u6x3 (d10765 v h) (neg2 b61) b47 (neg2 b40) (neg2 b42) b49
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b55 : ¬ v 55 := u4x0 h.g44.c7820 b41 b75 (neg2 b90)
  have b20 : v 20 := u4x1 h.g11.c2149 (neg2 b83) b55 b69
  have b15 : ¬ v 15 := u4x0 h.g2.c299 (neg2 b43) (neg2 b20) (neg2 b48)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d11321 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 56 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 49 ∨ v 36 ∨ v 47 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b21 : v 21 := u4x0 h.g46.c8133 b35 (neg2 b84) b49
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b64 : ¬ v 64 := u5x0 h.g30.c4957 b1 b77 b36 b91
  have b22 : v 22 := u4x0 h.g12.c2410 b26 b27 b64
  have b15 : v 15 := u4x0 h.g10.c1762 b19 b20 b64
  exact u4x4 h.g2.c237 (neg2 b15) (neg2 b22) (neg2 b21) (neg2 b28)

theorem d11322 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b54 : ¬ v 54 := u10x0 (d11309 v h) b47 (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u10x0 (d11317 v h) b47 (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u12x0 (d11318 v h) b36 b54 b47 b29 b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u7x0 (d11312 v h) b49 b54 b47 b41 b35 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u9x0 (d11313 v h) b5 b49 b47 b29 b85 b41 b35 (neg2 b70)
  have b6 : v 6 := u9x0 (d11319 v h) b5 b49 b36 b54 b29 b85 b41 b35
  have b82 : ¬ v 82 := u15x0 (d11320 v h) (neg2 b6) (neg2 b33) (neg2 b42) b49 b36 b54 b47 (neg2 b43) b85 b41 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b77 : v 77 := u11x0 (d11321 v h) b56 (neg2 b6) (neg2 b42) b49 b36 b47 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b55 : ¬ v 55 := u4x0 h.g44.c7820 b41 b75 (neg2 b90)
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  have b78 : ¬ v 78 := u5x0 h.g16.c3147 b29 b55 (neg2 b61) b35
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d11323 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 54 ∨ v 36 ∨ ¬ v 47 ∨ v 29 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  exact u4x4 h.g31.c5083 (neg2 b68) b29 b36 b91

theorem d11324 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 33 ∨ v 36 ∨ ¬ v 47 ∨ v 29 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : ¬ v 49 := u11x0 (d11323 v h) (neg2 b54) b36 (neg2 b47) b29 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b48)
  have b42 : v 42 := u4x2 h.g47.c8298 (neg2 b54) b35 b49
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  exact u4x4 h.g38.c7105 b5 b33 (neg2 b82) b85

theorem d11325 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 54 ∨ v 61 ∨ v 36 ∨ ¬ v 47 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u5x5 h.g20.c3630 (neg2 b71) b36 b54 b61 b42

theorem d11326 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 49 ∨ ¬ v 90 ∨ v 41 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  exact u4x4 h.g22.c3960 (neg2 b90) b41 b56 b42

theorem d11327 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b47 : v 47 := u9x0 (d11322 v h) (neg2 b43) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b54 : ¬ v 54 := u11x0 (d11324 v h) b33 b36 (neg2 b47) b29 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u10x0 (d11325 v h) b54 b61 b36 (neg2 b47) b85 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b77 : ¬ v 77 := u5x0 h.g25.c4277 b49 b54 b61 (neg2 b70)
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b42 : v 42 := u5x0 (d11326 v h) b49 (neg2 b90) b41 b35
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  exact u5x5 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57) b69

theorem d11328 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 54 ∨ v 47 ∨ v 43 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  exact u4x4 h.g17.c3318 (neg2 b84) b35 (neg2 b54) (neg2 b61)

theorem d11329 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 47 ∨ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d11328 v h) (neg2 b54) b47 b43 b35 (neg2 b70)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b5 : ¬ v 5 := u8x7 (d10970 v h) (neg2 b6) (neg2 b34) (neg2 b48) (neg2 b7) b85 b43 b49
  exact u4x4 h.g38.c7087 b5 b71 (neg2 b82) b85

theorem d11330 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 47 ∨ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b78 : ¬ v 78 := u5x3 h.g29.c4767 (neg2 b57) b1 b76 b43
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b61 : v 61 := u5x3 h.g24.c4133 (neg2 b71) b43 b47 (neg2 b70)
  have b55 : v 55 := u4x2 h.g17.c3309 (neg2 b84) b35 (neg2 b61)
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  have b42 : v 42 := u4x3 h.g22.c3969 (neg2 b90) b41 (neg2 b55)
  have b75 : v 75 := u4x2 h.g44.c7820 (neg2 b55) b41 (neg2 b90)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d11331 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 42 ∨ v 49 ∨ v 47 ∨ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : v 77 := u11x0 (d11315 v h) (neg2 b42) b49 (neg2 b36) b47 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b29 : v 29 := u4x2 h.g31.c5133 (neg2 b70) b43 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d11332 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u8x0 (d11327 v h) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b54 : ¬ v 54 := u9x0 (d11329 v h) b47 b43 b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b48)
  have b6 : v 6 := u9x0 (d11330 v h) b47 b43 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b42 : v 42 := u7x0 (d11312 v h) b49 b54 b47 b41 b35 (neg2 b70)
  have b5 : ¬ v 5 := u8x7 (d10970 v h) (neg2 b6) (neg2 b34) (neg2 b48) (neg2 b7) b85 b43 b49
  have b36 : ¬ v 36 := u11x0 (d11331 v h) (neg2 b42) b49 b47 b43 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b71 : ¬ v 71 := u5x2 h.g29.c4779 (neg2 b57) b1 b36 b43
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b69 : ¬ v 69 := u4x3 h.g21.c3770 (neg2 b76) b41 b54
  exact u5x5 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57) b69

theorem d11333 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 33 ∨ ¬ v 47 ∨ v 43 ∨ v 85 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  exact u4x4 h.g31.c5127 (neg2 b70) b43 (neg2 b71) (neg2 b78)

theorem d11334 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u8x0 (d11327 v h) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u8x0 (d11332 v h) b85 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b49 : ¬ v 49 := u8x0 (d11333 v h) b33 (neg2 b47) b43 b85 b41 (neg2 b7) (neg2 b48)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b29 : v 29 := u4x2 h.g31.c5136 (neg2 b70) b43 (neg2 b78)
  have b71 : ¬ v 71 := u4x2 h.g31.c5127 (neg2 b70) b43 (neg2 b78)
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b36 : ¬ v 36 := u11x7 (d10521 v h) b71 (neg2 b34) (neg2 b6) (neg2 b78) (neg2 b42) b85 b49 (neg2 b29) b5 (neg2 b48)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b63 : ¬ v 63 := u4x3 h.g25.c4281 (neg2 b77) b49 b54
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d11335 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 29 ∨ v 47 ∨ ¬ v 85 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b63 : v 63 := u5x3 h.g17.c3342 (neg2 b85) b29 (neg2 b54) b35
  exact u4x4 h.g26.c4433 (neg2 b82) b47 (neg2 b63) (neg2 b70)

theorem d11336 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 83 ∨ v 77 ∨ v 42 ∨ v 6 ∨ v 41 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b55 : ¬ v 55 := u5x2 h.g22.c3966 (neg2 b90) b41 (neg2 b62) b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d11337 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 69 ∨ v 62 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  exact u4x4 h.g14.c2815 (neg2 b83) b27 b26 b69

theorem d11338 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ v 47 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u7x0 (d11334 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b54 : ¬ v 54 := u6x0 (d11335 v h) b29 b47 (neg2 b85) b35 (neg2 b70)
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b50 : ¬ v 50 := u5x0 h.g27.c4592 b1 b29 b82 (neg2 b85)
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b83 : v 83 := u5x3 h.g29.c4781 (neg2 b57) b1 b29 (neg2 b85)
  have b62 : ¬ v 62 := u7x0 (d11336 v h) (neg2 b83) b77 b42 b6 b41 b35
  have b33 : v 33 := u4x2 h.g17.c3324 (neg2 b84) b35 b62
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b26 : v 26 := u7x0 (d11337 v h) b69 b62 (neg2 b83) (neg2 b84) (neg2 b49) (neg2 b48)
  have b5 : v 5 := u4x2 h.g7.c871 (neg2 b83) b6 b69
  exact u8x8 (d10995 v h) (neg2 b26) (neg2 b33) b50 (neg2 b40) (neg2 b34) (neg2 b36) (neg2 b7) (neg2 b5)

theorem d11339 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 90 ∨ ¬ v 29 ∨ ¬ v 54 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b50 : ¬ v 50 := u5x0 h.g27.c4581 b1 b75 b36 b43
  exact u4x4 h.g19.c3528 b36 b50 b41 b42

theorem d11340 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 43 ∨ v 6 ∨ v 47 ∨ ¬ v 85 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b29 : v 29 := u5x1 h.g17.c3342 (neg2 b85) (neg2 b54) b63 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b71 : ¬ v 71 := u6x0 (d11328 v h) (neg2 b54) b47 b43 b35 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b42 : v 42 := u10x0 (d11339 v h) b90 (neg2 b29) (neg2 b54) b43 b47 b41 b35 (neg2 b40) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b76 : v 76 := u5x2 h.g29.c4766 (neg2 b57) b1 (neg2 b78) (neg2 b85)
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  exact u4x4 h.g45.c8017 (neg2 b69) b41 (neg2 b76) b91

theorem d11341 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 54 ∨ v 43 ∨ v 6 ∨ v 47 ∨ ¬ v 85 ∨ v 41 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b36 : v 36 := u5x3 h.g31.c5120 (neg2 b70) b43 b77 (neg2 b85)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b29 : ¬ v 29 := u9x5 (d10292 v h) (neg2 b84) b43 b41 b6 b35 b42 (neg2 b36) (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  exact u5x5 h.g17.c3333 (neg2 b85) b29 b56 b63 b35

theorem d11342 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ v 54 ∨ v 63 ∨ ¬ v 57 ∨ v 43 ∨ v 6 ∨ v 47 ∨ ¬ v 85 ∨ v 41 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b83 : v 83 := u5x3 h.g29.c4781 (neg2 b57) b1 b29 (neg2 b85)
  have b56 : v 56 := u5x2 h.g17.c3333 (neg2 b85) b29 b63 b35
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  exact u5x5 h.g39.c7197 (neg2 b57) b5 b76 (neg2 b82) b47

theorem d11343 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 5 ∨ v 54 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 85 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b76 : v 76 := u5x2 h.g29.c4766 (neg2 b57) b1 (neg2 b78) (neg2 b85)
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  exact u4x4 h.g21.c3770 (neg2 b76) b41 b54 (neg2 b69)

theorem d11344 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 47 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u7x0 (d11334 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u9x0 (d11338 v h) (neg2 b49) b47 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b54 : ¬ v 54 := u10x0 (d11340 v h) b43 b6 b47 (neg2 b85) b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b42 : v 42 := u9x0 (d11341 v h) b54 b43 b6 b47 (neg2 b85) b41 b35 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b29 : v 29 := u11x0 (d11342 v h) b5 b54 b63 (neg2 b57) b43 b6 b47 (neg2 b85) b41 b35
  have b78 : ¬ v 78 := u7x0 (d11343 v h) b5 b54 (neg2 b57) b6 (neg2 b85) b41
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b36 : v 36 := u4x2 (d9511 v h) b1 (neg2 b71) (neg2 b85)
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d11345 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 49 ∨ v 47 ∨ ¬ v 85 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u4x2 h.g47.c8298 (neg2 b54) b35 b49
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b29 : v 29 := u6x1 (d11335 v h) (neg2 b54) b47 (neg2 b85) b35 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b71 : v 71 := u4x1 h.g38.c7089 b5 (neg2 b82) b47
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u4x4 h.g31.c5124 (neg2 b70) b43 (neg2 b71) b84

theorem d11346 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 29 ∨ v 49 ∨ v 47 ∨ ¬ v 85 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b63 : v 63 := u5x3 h.g18.c3351 (neg2 b85) b29 b33 b35
  exact u4x4 h.g49.c8538 (neg2 b63) b49 b35 (neg2 b84)

theorem d11347 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 29 ∨ v 49 ∨ ¬ v 85 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  exact u5x5 h.g17.c3333 (neg2 b85) b29 b56 b63 b35

theorem d11348 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 61 ∨ v 68 ∨ v 29 ∨ v 5 ∨ v 47 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : ¬ v 71 := u5x0 h.g5.c547 b1 b5 b6 b68
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  exact u5x5 h.g29.c4874 (neg2 b61) b29 b76 (neg2 b78) (neg2 b85)

theorem d11349 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 71 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 42 ∨ v 54 ∨ ¬ v 34 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c340 (neg2 b36) (neg2 b26) (neg2 b40)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  exact u5x5 h.g12.c2475 (neg2 b71) b22 b54 b27 b28

theorem d11350 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 5 ∨ v 54 ∨ v 49 ∨ v 47 ∨ ¬ v 85 ∨ v 41 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u7x0 (d11312 v h) b49 b54 b47 b41 b35 (neg2 b70)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b33 : v 33 := u7x0 (d11346 v h) b29 b49 b47 (neg2 b85) b35 (neg2 b70)
  have b84 : ¬ v 84 := u5x0 (d11347 v h) b29 b49 (neg2 b85) b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b56 : v 56 := u5x2 h.g17.c3333 (neg2 b85) b29 b63 b35
  have b78 : ¬ v 78 := u4x2 h.g29.c4892 (neg2 b61) b29 (neg2 b85)
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b26 : ¬ v 26 := u8x0 (d11349 v h) (neg2 b71) (neg2 b33) (neg2 b36) (neg2 b42) b54 (neg2 b34) (neg2 b40)
  have b60 : ¬ v 60 := u5x0 h.g39.c7278 b26 b76 (neg2 b82) b47
  have b74 : v 74 := u4x1 h.g39.c7170 b26 (neg2 b82) b47
  have b46 : v 46 := u4x0 h.g24.c4106 b47 b60 (neg2 b70)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  exact u5x5 h.g20.c3715 (neg2 b74) b39 b54 b41 b68

theorem d11351 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 ∨ v 49 ∨ ¬ v 85 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  exact u5x5 (d11347 v h) (neg2 b84) b29 b49 (neg2 b85) b35

theorem d11352 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 29 ∨ v 5 ∨ v 47 ∨ ¬ v 85 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b33 : v 33 := u4x1 h.g38.c7104 b5 b78 b47
  have b36 : v 36 := u4x2 (d9511 v h) b1 (neg2 b71) (neg2 b85)
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d11353 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u7x0 (d11334 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u8x0 (d11344 v h) b47 b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b54 : ¬ v 54 := u9x0 (d11345 v h) b49 b47 (neg2 b85) (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u7x0 (d11312 v h) b49 b54 b47 b41 b35 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b43 : ¬ v 43 := u11x0 (d11350 v h) b5 b54 b49 b47 (neg2 b85) b41 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b29 : v 29 := u6x0 (d11351 v h) b43 b49 (neg2 b85) b35 (neg2 b70)
  have b78 : v 78 := u6x0 (d11352 v h) (neg2 b29) b5 b47 (neg2 b85) (neg2 b40)
  have b76 : v 76 := u5x2 h.g29.c4766 (neg2 b57) b1 (neg2 b78) (neg2 b85)
  have b69 : v 69 := u5x4 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57)
  exact u4x4 h.g21.c3770 (neg2 b76) b41 b54 (neg2 b69)

theorem d11354 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 42 ∨ v 5 ∨ v 6 ∨ v 33 ∨ ¬ v 85 ∨ v 41 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b78 : v 78 := u4x2 h.g38.c7103 b5 b33 (neg2 b89)
  have b29 : v 29 := u4x1 h.g28.c4703 (neg2 b54) (neg2 b78) (neg2 b85)
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b36 : ¬ v 36 := u9x6 (d10293 v h) b43 b41 b6 b35 (neg2 b29) b42 b5 (neg2 b70)
  have b56 : v 56 := u5x2 h.g21.c3824 (neg2 b85) b36 b41 (neg2 b69)
  exact u4x4 h.g23.c4019 b43 (neg2 b56) (neg2 b63) (neg2 b70)

theorem d11355 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 85 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  exact u3x3 (d10810 v h) b29 (neg2 b85) b36

theorem d11356 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : v 85 := u7x0 (d11334 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u7x0 (d11353 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11355 v h) (neg2 b47) (neg2 b85) (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u10x0 (d11354 v h) b42 b5 b6 b33 (neg2 b85) b41 b35 (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b62 : v 62 := u6x1 (d10284 v h) (neg2 b34) (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)
  exact u8x8 (d10291 v h) (neg2 b62) (neg2 b84) b43 b41 b6 b35 b42 (neg2 b70)

theorem d11357 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 56 ∨ ¬ v 62 ∨ v 84 ∨ ¬ v 82 ∨ v 5 ∨ ¬ v 29 ∨ v 43 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 85 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b36 : v 36 := u5x1 h.g21.c3824 (neg2 b85) b56 b41 (neg2 b69)
  have b57 : ¬ v 57 := u5x0 h.g39.c7213 b5 b33 (neg2 b82) b90
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b75 : v 75 := u5x2 h.g43.c7684 (neg2 b50) b6 b41 b89
  have b76 : ¬ v 76 := u5x2 h.g43.c7693 (neg2 b50) b6 b41 b89
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b32 : v 32 := u7x0 (d10543 v h) (neg2 b40) (neg2 b68) (neg2 b62) b90 (neg2 b47) b84
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d11358 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 89 ∨ v 84 ∨ ¬ v 54 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : v 39 := u4x2 h.g36.c6649 (neg2 b54) b32 b89
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d11359 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 5 ∨ v 49 ∨ ¬ v 47 ∨ ¬ v 85 ∨ v 41 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11355 v h) (neg2 b47) (neg2 b85) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u6x0 (d11351 v h) b43 b49 (neg2 b85) b35 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b61 : ¬ v 61 := u5x3 h.g17.c3264 (neg2 b82) b33 (neg2 b54) b35
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b56 : ¬ v 56 := u4x2 h.g25.c4287 (neg2 b77) b49 b61
  have b6 : v 6 := u14x0 (d11357 v h) b56 (neg2 b62) b84 (neg2 b82) b5 (neg2 b29) b43 b33 (neg2 b47) (neg2 b85) b41 (neg2 b40) (neg2 b70)
  have b32 : v 32 := u7x0 (d11358 v h) b89 b84 (neg2 b54) (neg2 b47) (neg2 b40) (neg2 b70)
  have b36 : ¬ v 36 := u7x4 (d10549 v h) (neg2 b32) b71 (neg2 b34) (neg2 b6) (neg2 b29) (neg2 b48)
  have b88 : ¬ v 88 := u4x2 (d9514 v h) (neg2 b32) b36 (neg2 b85)
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b26 : v 26 := u4x0 h.g39.c7186 b33 (neg2 b82) b88
  have b27 : v 27 := u4x0 h.g43.c7666 (neg2 b76) b41 b88
  exact u4x4 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b27) (neg2 b48)

theorem d11360 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 54 ∨ v 49 ∨ v 43 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b61 : v 61 := u5x3 h.g24.c4115 (neg2 b71) b43 b54 (neg2 b70)
  exact u4x4 h.g48.c8484 (neg2 b61) b35 (neg2 b84) b49

theorem d11361 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 36 ∨ v 64 ∨ ¬ v 42 ∨ v 49 ∨ v 35 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b14 : v 14 := u4x0 h.g46.c8106 b35 (neg2 b84) b49
  have b22 : ¬ v 22 := u4x0 h.g3.c342 (neg2 b36) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b8 : ¬ v 8 := u4x0 h.g1.c195 (neg2 b36) (neg2 b14) (neg2 b42)
  have b12 : ¬ v 12 := u4x0 h.g1.c209 (neg2 b40) (neg2 b14) (neg2 b42)
  have b27 : v 27 := u4x2 h.g12.c2410 b22 b26 b64
  have b13 : v 13 := u4x2 h.g8.c1114 b8 b12 b64
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d11362 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 64 ∨ v 54 ∨ ¬ v 29 ∨ v 49 ∨ v 43 ∨ v 33 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b84 : ¬ v 84 := u7x0 (d11361 v h) (neg2 b36) b64 (neg2 b42) b49 b35 (neg2 b40)
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b45 : ¬ v 45 := u4x1 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b48)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  have b44 : ¬ v 44 := u4x1 h.g3.c409 (neg2 b30) (neg2 b34) (neg2 b48)
  have b37 : ¬ v 37 := u4x3 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d11363 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 54 ∨ v 5 ∨ v 49 ∨ v 43 ∨ v 33 ∨ ¬ v 85 ∨ v 41 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u6x0 (d11351 v h) b43 b49 (neg2 b85) b35 (neg2 b70)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b36 : ¬ v 36 := u11x0 (d11362 v h) b64 b54 (neg2 b29) b49 b43 b33 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b91 : ¬ v 91 := u4x0 h.g19.c3516 b35 b33 (neg2 b61)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  exact u5x5 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b84 b91

theorem d11364 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 6 ∨ v 54 ∨ v 5 ∨ v 49 ∨ v 43 ∨ v 33 ∨ ¬ v 85 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b29 : v 29 := u6x0 (d11351 v h) b43 b49 (neg2 b85) b35 (neg2 b70)
  have b32 : ¬ v 32 := u7x0 (d10549 v h) b71 (neg2 b34) (neg2 b6) (neg2 b36) (neg2 b29) (neg2 b48)
  have b64 : v 64 := u11x1 (d11362 v h) (neg2 b36) b54 (neg2 b29) b49 b43 b33 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b61 : ¬ v 61 := u4x2 h.g16.c3138 b32 b33 b35
  have b63 : v 63 := u5x3 h.g7.c920 (neg2 b85) b1 b5 (neg2 b64)
  have b77 : ¬ v 77 := u5x0 h.g25.c4277 b49 b54 b61 (neg2 b70)
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  exact u4x4 h.g31.c5115 (neg2 b70) b43 b77 b84

theorem d11365 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b85 : v 85 := u7x0 (d11334 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u7x0 (d11353 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11355 v h) (neg2 b47) (neg2 b85) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u7x0 (d11356 v h) b41 (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b54 : ¬ v 54 := u10x0 (d11359 v h) b5 b49 (neg2 b47) (neg2 b85) b41 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b6 : v 6 := u12x0 (d11363 v h) b54 b5 b49 b43 b33 (neg2 b85) b41 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u12x0 (d11364 v h) (neg2 b6) b54 b5 b49 b43 b33 (neg2 b85) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g19.c3516 b35 b33 (neg2 b61)
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b78 : v 78 := u6x1 (d11282 v h) (neg2 b31) (neg2 b6) b71 (neg2 b34) (neg2 b48)
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  exact u5x5 h.g29.c4901 (neg2 b62) b36 b76 (neg2 b78) (neg2 b85)

theorem d11366 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 85 ∨ ¬ v 62 ∨ v 61 ∨ v 82 ∨ v 47 ∨ ¬ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b50 : ¬ v 50 := u5x0 h.g43.c7679 b6 b75 b82 (neg2 b90)
  have b36 : v 36 := u4x0 h.g19.c3525 b50 (neg2 b62) b42
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b71 : ¬ v 71 := u5x0 h.g24.c4133 b43 b47 b61 (neg2 b70)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d11367 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 33 ∨ v 47 ∨ ¬ v 41 ∨ ¬ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b61 : ¬ v 61 := u4x3 h.g17.c3327 (neg2 b84) b35 b33
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b42 : v 42 := u5x2 (d9761 v h) b49 b35 (neg2 b84) (neg2 b70)
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b50 : ¬ v 50 := u5x0 h.g27.c4573 b1 b75 b82 b89
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b36 : ¬ v 36 := u7x1 (d11361 v h) (neg2 b84) b64 (neg2 b42) b49 b35 (neg2 b40)
  exact u4x4 h.g19.c3523 b36 b50 (neg2 b62) b64

theorem d11368 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : v 41 := u6x0 (d11365 v h) (neg2 b7) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b61 : ¬ v 61 := u4x3 h.g17.c3327 (neg2 b84) b35 b33
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b49 : v 49 := u8x0 (d11367 v h) b33 b47 (neg2 b41) (neg2 b7) b35 (neg2 b40) (neg2 b70)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b85 : v 85 := u11x1 (d11366 v h) (neg2 b49) (neg2 b62) b61 b82 b47 (neg2 b41) (neg2 b7) b35 (neg2 b34) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 h.g27.c4574 b1 b75 b82 (neg2 b85)
  have b36 : v 36 := u4x0 h.g19.c3525 b50 (neg2 b62) b42
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b56 : ¬ v 56 := u5x0 h.g28.c4736 b43 b75 b82 (neg2 b85)
  exact u5x5 h.g17.c3333 (neg2 b85) b29 b56 b63 b35

theorem d11369 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 29 ∨ v 41 ∨ v 75 ∨ ¬ v 78 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b90 : v 90 := u5x4 h.g29.c4783 (neg2 b57) b1 b29 (neg2 b78)
  exact u4x4 h.g44.c7820 (neg2 b55) b41 b75 (neg2 b90)

theorem d11370 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 49 ∨ v 41 ∨ ¬ v 77 ∨ v 75 ∨ v 85 ∨ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b42 : v 42 := u4x2 h.g46.c8080 b7 b35 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c426 (neg2 b43) (neg2 b42) (neg2 b49)
  have b57 : ¬ v 57 := u6x0 (d11369 v h) b29 b41 b75 (neg2 b78) b7
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b55 : v 55 := u5x2 h.g16.c3147 (neg2 b78) b29 (neg2 b61) b35
  exact u4x4 h.g44.c7820 (neg2 b55) b41 b75 (neg2 b90)

theorem d11371 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 41 ∨ v 47 ∨ v 84 ∨ v 85 ∨ v 7 ∨ ¬ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b5 : v 5 := u4x2 h.g6.c708 (neg2 b77) b7 (neg2 b57)
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d11372 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 85 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b42 : v 42 := u4x2 h.g46.c8080 b7 b35 b85
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b43 : v 43 := u8x0 (d11371 v h) b41 b47 b84 b85 b7 (neg2 b34) (neg2 b70)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b49 : ¬ v 49 := u10x1 (d11370 v h) (neg2 b43) b41 (neg2 b77) b75 b85 b7 b35 (neg2 b34) (neg2 b48)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u6x3 (d10765 v h) (neg2 b61) b47 (neg2 b40) (neg2 b42) b49
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  have b55 : v 55 := u5x2 h.g16.c3147 (neg2 b78) b29 (neg2 b61) b35
  exact u5x5 h.g44.c7817 (neg2 b55) b41 b75 (neg2 b83) (neg2 b90)

theorem d11373 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 85 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u4x2 h.g46.c8080 b7 b35 b85
  have b47 : v 47 := u6x0 (d11372 v h) b85 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b62 : v 62 := u5x3 h.g16.c3162 (neg2 b78) b29 b33 b35
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b5 : v 5 := u5x2 h.g6.c735 (neg2 b78) b1 (neg2 b57) b7
  have b55 : v 55 := u5x2 h.g6.c717 (neg2 b78) b1 (neg2 b57) b7
  have b50 : ¬ v 50 := u5x2 h.g6.c726 (neg2 b78) b1 (neg2 b57) b7
  have b75 : v 75 := u6x3 (d11369 v h) (neg2 b57) b29 b41 (neg2 b78) b7
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b68 : ¬ v 68 := u5x0 h.g41.c7499 b33 (neg2 b75) b84 (neg2 b89)
  have b77 : v 77 := u8x0 (d9812 v h) (neg2 b62) b85 b36 b29 b50 b7 b6
  have b56 : v 56 := u5x2 h.g8.c1041 (neg2 b90) b6 (neg2 b57) b7
  exact u5x5 h.g25.c4285 (neg2 b77) b49 (neg2 b56) b61 b68

theorem d11374 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u4x2 h.g46.c8080 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b47 : v 47 := u6x0 (d11372 v h) b85 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b43 : ¬ v 43 := u6x0 (d11373 v h) b85 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b6 : v 6 := u4x0 h.g42.c7576 b71 b41 b85
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d11375 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 29 ∨ v 41 ∨ v 47 ∨ ¬ v 85 ∨ v 7 ∨ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b54 : ¬ v 54 := u6x0 (d11335 v h) b29 b47 (neg2 b85) b35 (neg2 b70)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b82 : ¬ v 82 := u5x3 h.g41.c7546 (neg2 b70) b47 b77 b91
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b50 : ¬ v 50 := u5x0 h.g27.c4592 b1 b29 b82 (neg2 b85)
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b83 : v 83 := u5x3 h.g29.c4781 (neg2 b57) b1 b29 (neg2 b85)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  exact u5x5 h.g44.c7817 (neg2 b55) b41 b75 (neg2 b83) (neg2 b90)

theorem d11376 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 41 ∨ v 47 ∨ ¬ v 85 ∨ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b42 : v 42 := u8x0 (d11375 v h) b29 b41 b47 (neg2 b85) b7 b35 (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b50 : v 50 := u6x1 (d10802 v h) b35 b7 b29 (neg2 b85) b49
  exact u5x5 h.g27.c4595 (neg2 b50) b1 b29 (neg2 b78) (neg2 b85)

theorem d11378 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 57 ∨ v 41 ∨ v 47 ∨ ¬ v 85 ∨ v 7 ∨ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : ¬ v 50 := u5x2 h.g7.c915 (neg2 b85) b1 (neg2 b57) b7
  have b90 : v 90 := u5x4 h.g48.c8374 (neg2 b57) b7 b35 (neg2 b84)
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  have b75 : v 75 := u4x2 h.g44.c7820 (neg2 b55) b41 (neg2 b90)
  have b76 : ¬ v 76 := u4x2 h.g44.c7829 (neg2 b55) b41 (neg2 b90)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b36 : v 36 := u5x3 h.g29.c4769 (neg2 b57) b1 b76 (neg2 b85)
  have b33 : v 33 := u4x2 h.g17.c3327 (neg2 b84) b35 (neg2 b61)
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d11379 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d11374 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u8x0 (d11376 v h) b41 b47 (neg2 b85) b7 b35 (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b56 : v 56 := u5x2 h.g7.c906 (neg2 b85) b1 (neg2 b57) b7
  have b84 : ¬ v 84 := u9x0 (d11378 v h) (neg2 b57) b41 b47 (neg2 b85) b7 b35 (neg2 b40) (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b29 : v 29 := u4x2 h.g31.c5133 (neg2 b70) b43 b84
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  exact u5x5 h.g28.c4742 (neg2 b56) b43 b75 b36 (neg2 b85)

theorem d11380 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u5x0 (d11374 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : v 41 := u6x0 (d11379 v h) b47 b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b61 : ¬ v 61 := u4x3 h.g17.c3327 (neg2 b84) b35 b33
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b49 : v 49 := u4x3 h.g46.c8079 b7 b35 (neg2 b84)
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b42 : ¬ v 42 := u4x2 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b49)
  have b50 : ¬ v 50 := u5x0 h.g27.c4574 b1 b75 b82 (neg2 b85)
  have b36 : v 36 := u4x0 h.g19.c3525 b50 (neg2 b62) b42
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  exact u5x5 h.g18.c3351 (neg2 b85) b29 b33 b63 b35

theorem d11381 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 42 ∨ ¬ v 49 ∨ v 43 ∨ v 41 ∨ ¬ v 47 ∨ v 7 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b62 : v 62 := u6x1 (d10284 v h) (neg2 b34) (neg2 b49) (neg2 b47) (neg2 b84) (neg2 b48)
  have b6 : v 6 := u8x4 (d10291 v h) (neg2 b62) (neg2 b84) b43 b41 b35 b42 (neg2 b70)
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b57 : ¬ v 57 := u4x3 h.g7.c897 (neg2 b84) b7 b5
  exact u4x4 h.g23.c4016 b43 (neg2 b56) b57 (neg2 b70)

theorem d11382 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : v 85 := u5x0 (d11374 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u5x0 (d11380 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11355 v h) (neg2 b47) (neg2 b85) (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b84 : ¬ v 84 := u10x0 (d11381 v h) b42 (neg2 b49) b43 b41 (neg2 b47) b7 b35 (neg2 b34) (neg2 b48)
  have b77 : v 77 := u5x2 h.g31.c5113 (neg2 b70) b43 b84 b91
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b89 : v 89 := u5x4 h.g47.c8287 (neg2 b54) b35 (neg2 b77) b42
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  exact u4x4 h.g23.c4010 b43 b50 (neg2 b63) (neg2 b70)

theorem d11383 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 77 ∨ v 49 ∨ ¬ v 47 ∨ ¬ v 85 ∨ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b56 : ¬ v 56 := u5x2 h.g25.c4286 (neg2 b77) b49 b61 (neg2 b70)
  have b5 : v 5 := u4x2 h.g6.c705 (neg2 b77) b7 b61
  have b6 : v 6 := u5x3 h.g7.c909 (neg2 b85) b1 b56 b7
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d11384 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d11368 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u5x0 (d11374 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u5x0 (d11380 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11355 v h) (neg2 b47) (neg2 b85) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u5x0 (d11382 v h) b35 (neg2 b34) (neg2 b40) (neg2 b48)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b61 : v 61 := u7x0 (d11383 v h) (neg2 b77) b49 (neg2 b47) (neg2 b85) b7 (neg2 b48)
  have b82 : ¬ v 82 := u4x0 h.g17.c3273 b33 (neg2 b61) b35
  have b89 : ¬ v 89 := u4x0 h.g18.c3462 b33 (neg2 b61) b35
  have b50 : ¬ v 50 := u5x0 h.g47.c8184 b7 b35 b82 b49
  have b57 : ¬ v 57 := u7x3 (d10957 v h) b35 b41 b89 b7 (neg2 b85) b49
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d11385 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 71 ∨ v 76 ∨ v 41 ∨ v 29 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b42 : v 42 := u4x1 h.g48.c8496 (neg2 b62) b76 b49
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b64 : ¬ v 64 := u5x4 h.g6.c737 (neg2 b78) b1 b5 b6
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b89 : ¬ v 89 := u4x0 h.g18.c3458 b33 b63 (neg2 b68)
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b77 : ¬ v 77 := u5x0 h.g25.c4295 b49 b47 b61 (neg2 b70)
  have b90 : v 90 := u5x2 (d10419 v h) (neg2 b78) (neg2 b68) b89 b29
  have b83 : v 83 := u5x3 h.g39.c7212 (neg2 b57) b5 b33 b47
  exact u5x5 h.g45.c8006 (neg2 b69) b41 b77 (neg2 b83) (neg2 b90)

theorem d11386 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 76 ∨ ¬ v 70 ∨ v 41 ∨ v 29 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u12x0 (d11385 v h) (neg2 b71) b76 b41 b29 b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40) (neg2 b70)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b64 : v 64 := u9x2 (d10277 v h) b47 b49 b6 b41 b29 b42 b5 (neg2 b70)
  exact u5x5 h.g5.c548 (neg2 b71) b1 b5 b6 (neg2 b64)

theorem d11387 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 85 ∨ v 29 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  exact u11x11 (d11386 v h) (neg2 b71) b76 (neg2 b70) b41 b29 b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)

theorem d11388 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ v 47 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b36 : ¬ v 36 := u4x0 h.g4.c425 (neg2 b43) (neg2 b41) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b55 : v 55 := u8x0 (d9758 v h) (neg2 b84) b49 b42 b6 b36 b29 (neg2 b70)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  exact u4x4 h.g19.c3534 b36 (neg2 b55) (neg2 b62) b42

theorem d11389 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 84 ∨ ¬ v 85 ∨ v 41 ∨ v 29 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b54 : ¬ v 54 := u4x0 h.g28.c4700 b29 b82 (neg2 b85)
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b42 : v 42 := u4x1 h.g48.c8496 (neg2 b62) b76 b49
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b57 : ¬ v 57 := u7x3 (d11343 v h) (neg2 b78) b5 b54 b6 (neg2 b85) b41
  exact u4x4 h.g15.c3052 b29 b33 b57 b64

theorem d11390 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 41 ∨ v 29 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u10x1 (d11387 v h) b41 b29 b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  exact u9x9 (d10277 v h) b47 b49 b64 b6 b41 b29 b42 b5 (neg2 b70)

theorem d11391 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ ¬ v 70 ∨ v 47 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : v 85 := u10x1 (d11387 v h) b41 b29 b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40) (neg2 b70)
  have b33 : ¬ v 33 := u10x0 (d11390 v h) b41 b29 b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40) (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  exact u11x11 (d11389 v h) b33 (neg2 b84) (neg2 b85) b41 b29 b47 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)

theorem d11392 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u7x0 (d11388 v h) (neg2 b43) b47 b6 (neg2 b34) (neg2 b40) (neg2 b48)
  exact u9x9 (d11391 v h) b41 b29 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)

theorem d11393 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 29 ∨ v 41 ∨ v 43 ∨ v 47 ∨ v 6 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b36 : v 36 := u5x3 h.g29.c4770 (neg2 b57) b1 b76 b43
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b42 : ¬ v 42 := u4x3 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  exact u4x4 h.g48.c8496 (neg2 b62) b42 b76 b49

theorem d11394 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 42 ∨ v 82 ∨ ¬ v 62 ∨ v 41 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b43 : ¬ v 43 := u6x0 (d11392 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u9x1 (d11391 v h) b41 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)
  have b85 : v 85 := u9x0 (d11393 v h) (neg2 b29) b41 b43 b47 b6 b49 (neg2 b35) (neg2 b70)
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b5 : v 5 := u6x2 (d11352 v h) b78 (neg2 b29) b47 (neg2 b85) (neg2 b40)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b90 : ¬ v 90 := u4x3 h.g42.c7586 b6 (neg2 b76) b41
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b71 : ¬ v 71 := u5x0 h.g24.c4133 b43 b47 b61 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g28.c4737 b43 b75 b82
  have b83 : v 83 := u15x4 (d10947 v h) b78 (neg2 b62) b90 b71 (neg2 b40) (neg2 b34) (neg2 b35) b42 (neg2 b57) b6 (neg2 b7) b49 (neg2 b5) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b69 : ¬ v 69 := u5x0 h.g45.c8014 b41 (neg2 b76) (neg2 b83) b91
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d11395 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 71 ∨ v 78 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d11396 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 71 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b45 : ¬ v 45 := u4x1 h.g3.c413 (neg2 b31) (neg2 b34) (neg2 b48)
  have b38 : ¬ v 38 := u4x3 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31)
  exact u4x4 h.g33.c5796 b3 b71 b38 b45

theorem d11397 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 33 ∨ ¬ v 62 ∨ v 41 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b43 : ¬ v 43 := u6x0 (d11392 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u9x1 (d11391 v h) b41 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)
  have b85 : v 85 := u9x0 (d11393 v h) (neg2 b29) b41 b43 b47 b6 b49 (neg2 b35) (neg2 b70)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g42.c7586 b6 (neg2 b76) b41
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b36 : v 36 := u5x3 h.g31.c5120 (neg2 b70) b43 b77 (neg2 b85)
  have b61 : v 61 := u10x0 (d11394 v h) b42 b82 (neg2 b62) b41 b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b91 : v 91 := u5x4 h.g45.c8014 (neg2 b69) b41 (neg2 b76) (neg2 b83)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b71 : ¬ v 71 := u5x2 h.g28.c4745 (neg2 b56) b43 b82 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d11395 v h) b71 b78 (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b39 : v 39 := u7x4 (d9766 v h) (neg2 b62) b32 b42 b49 b78 b6
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  have b31 : ¬ v 31 := u8x0 (d11396 v h) b71 (neg2 b36) (neg2 b29) (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b38 : v 38 := u4x1 h.g34.c6217 (neg2 b62) b31 b90
  have b45 : v 45 := u4x3 h.g33.c5997 (neg2 b54) b31 b82
  exact u4x4 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39) (neg2 b46)

theorem d11398 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 84 ∨ v 41 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b43 : ¬ v 43 := u6x0 (d11392 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u9x1 (d11391 v h) b41 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)
  have b85 : v 85 := u9x0 (d11393 v h) (neg2 b29) b41 b43 b47 b6 b49 (neg2 b35) (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b42 : v 42 := u9x0 (d11397 v h) b33 (neg2 b62) b41 b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b69 : v 69 := u5x4 h.g6.c733 (neg2 b78) b1 b5 (neg2 b57)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b56 : v 56 := u5x2 h.g21.c3824 (neg2 b85) b36 b41 (neg2 b69)
  exact u4x4 h.g47.c8340 (neg2 b56) b49 (neg2 b77) (neg2 b84)

theorem d11399 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 41 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u9x1 (d11391 v h) b41 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)
  have b43 : ¬ v 43 := u6x0 (d11392 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b33 : v 33 := u8x0 (d11398 v h) (neg2 b84) b41 b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  exact u4x4 h.g31.c5121 (neg2 b70) b43 b77 b36

theorem d11400 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b43 : ¬ v 43 := u6x0 (d11392 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u9x1 (d11391 v h) b41 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b35) (neg2 b40)
  have b85 : v 85 := u9x0 (d11393 v h) (neg2 b29) b41 b43 b47 b6 b49 (neg2 b35) (neg2 b70)
  have b84 : ¬ v 84 := u7x0 (d11399 v h) b41 b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  exact u5x5 (d9286 v h) b49 b42 (neg2 b77) b36 (neg2 b85)

theorem d11401 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u6x0 (d11392 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b41 : v 41 := u6x0 (d11400 v h) b47 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b36 : v 36 := u4x3 h.g31.c5121 (neg2 b70) b43 b77
  have b85 : v 85 := u4x3 h.g42.c7579 b6 (neg2 b76) b78
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d11402 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 71 ∨ v 76 ∨ v 36 ∨ v 29 ∨ v 33 ∨ v 41 ∨ v 6 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b68 : v 68 := u5x4 h.g4.c538 (neg2 b71) b1 (neg2 b50) b6
  exact u4x4 h.g18.c3458 (neg2 b89) b33 b63 (neg2 b68)

theorem d11403 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b85 : ¬ v 85 := u6x2 (d11355 v h) (neg2 b43) (neg2 b47) (neg2 b34) (neg2 b40) (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b42 : v 42 := u9x0 (d11402 v h) (neg2 b71) b76 b36 b29 b33 b41 b6 b49
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b64 : ¬ v 64 := u5x4 h.g5.c548 (neg2 b71) b1 b5 b6
  have b68 : v 68 := u5x4 h.g5.c547 (neg2 b71) b1 b5 b6
  have b69 : v 69 := u5x4 h.g6.c736 (neg2 b78) b1 b5 b6
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b62 : v 62 := u5x3 h.g16.c3143 (neg2 b78) b29 b55 (neg2 b68)
  have b90 : v 90 := u5x4 h.g29.c4786 (neg2 b57) b1 b29 b36
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b56 : v 56 := u5x2 h.g22.c3956 (neg2 b90) b41 (neg2 b62) (neg2 b69)
  have b63 : v 63 := u4x2 h.g18.c3458 (neg2 b89) b33 (neg2 b68)
  have b84 : v 84 := u4x2 h.g41.c7508 (neg2 b68) b33 (neg2 b89)
  exact u5x5 h.g26.c4478 (neg2 b84) b49 (neg2 b56) (neg2 b63) (neg2 b70)

theorem d11404 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 43 ∨ v 33 ∨ v 41 ∨ v 6 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b78 : ¬ v 78 := u4x3 h.g31.c5127 (neg2 b70) b43 (neg2 b71)
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b37 : v 37 := u4x0 h.g19.c3564 (neg2 b55) b41 b42
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b31 : v 31 := u4x1 h.g33.c5806 b3 b78 b85
  have b30 : v 30 := u4x1 h.g31.c5158 b2 b78 b85
  exact u4x4 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b31) (neg2 b38)

theorem d11405 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 29 ∨ v 42 ∨ ¬ v 85 ∨ v 43 ∨ v 33 ∨ ¬ v 47 ∨ v 6 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b36 : v 36 := u4x3 h.g31.c5139 (neg2 b70) b43 b29
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g42.c7586 b6 (neg2 b76) b41
  have b63 : ¬ v 63 := u5x3 h.g26.c4469 (neg2 b84) b49 b55 (neg2 b70)
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b68 : ¬ v 68 := u5x4 h.g17.c3341 (neg2 b85) b29 (neg2 b54) b63
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b83 : v 83 := u5x3 h.g29.c4782 (neg2 b57) b1 b29 b43
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  have b64 : ¬ v 64 := u5x4 h.g6.c851 (neg2 b83) b6 b55 (neg2 b57)
  have b91 : v 91 := u5x4 h.g45.c8014 (neg2 b69) b41 (neg2 b76) (neg2 b83)
  have b12 : ¬ v 12 := u7x0 (d10941 v h) (neg2 b47) b64 (neg2 b40) b50 (neg2 b36) (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b89 : ¬ v 89 := u4x3 h.g38.c7133 b12 b33 (neg2 b82)
  have b75 : ¬ v 75 := u4x0 h.g9.c1297 b12 b61 b68
  exact u5x5 h.g47.c8332 (neg2 b56) b49 b75 b42 b89

theorem d11406 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 42 ∨ ¬ v 85 ∨ v 43 ∨ v 33 ∨ ¬ v 47 ∨ v 6 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b76 : ¬ v 76 := u11x0 (d11405 v h) b29 b42 (neg2 b85) b43 b33 (neg2 b47) b6 b49 (neg2 b40) (neg2 b48)
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b37 : v 37 := u4x0 h.g19.c3564 (neg2 b55) b41 b42
  have b5 : v 5 := u4x1 h.g5.c655 (neg2 b75) b6 b68
  have b45 : ¬ v 45 := u4x1 h.g4.c433 (neg2 b38) (neg2 b40) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b44 : ¬ v 44 := u4x1 h.g4.c429 (neg2 b37) (neg2 b40) (neg2 b47)
  have b2 : ¬ v 2 := u4x0 h.g0.c93 (neg2 b37) (neg2 b5) (neg2 b40)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b30 : v 30 := u4x1 h.g31.c5160 b2 b78 b44
  exact u4x4 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b31) (neg2 b38)

theorem d11407 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 71 ∨ v 90 ∨ ¬ v 85 ∨ v 43 ∨ v 33 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u5x3 h.g28.c4745 (neg2 b56) b43 (neg2 b71) (neg2 b85)
  have b61 : v 61 := u5x3 h.g24.c4124 (neg2 b71) b43 (neg2 b56) (neg2 b70)
  exact u4x4 h.g40.c7321 (neg2 b61) b33 (neg2 b82) b90

theorem d11408 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 63 ∨ ¬ v 76 ∨ v 33 ∨ v 41 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : v 89 := u5x4 h.g43.c7693 (neg2 b50) b6 (neg2 b76) b41
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  exact u4x4 h.g18.c3458 (neg2 b89) b33 b63 (neg2 b68)

theorem d11409 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 57 ∨ v 90 ∨ v 55 ∨ v 77 ∨ v 42 ∨ ¬ v 85 ∨ v 43 ∨ v 33 ∨ v 41 ∨ v 6 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u7x0 (d11407 v h) (neg2 b71) b90 (neg2 b85) b43 b33 (neg2 b70)
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b69 : v 69 := u4x3 h.g7.c853 (neg2 b83) b6 b55
  exact u4x4 h.g45.c8008 (neg2 b69) b41 b77 b91

theorem d11410 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 84 ∨ v 42 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u10x0 (d11406 v h) b42 (neg2 b85) b43 b33 (neg2 b47) b6 b49 (neg2 b40) (neg2 b48)
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b36 : v 36 := u4x3 h.g31.c5121 (neg2 b70) b43 b77
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g42.c7586 b6 (neg2 b76) b41
  have b63 : ¬ v 63 := u5x3 h.g26.c4469 (neg2 b84) b49 b55 (neg2 b70)
  have b50 : ¬ v 50 := u6x0 (d11408 v h) b63 (neg2 b76) b33 b41 b6
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b71 : ¬ v 71 := u12x0 (d11409 v h) (neg2 b57) b90 b55 b77 b42 (neg2 b85) b43 b33 b41 b6 (neg2 b70)
  have b32 : ¬ v 32 := u7x0 (d11395 v h) b71 b78 (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b31 : ¬ v 31 := u8x0 (d11396 v h) b71 (neg2 b36) (neg2 b29) (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b39 : v 39 := u7x4 (d9766 v h) (neg2 b62) b32 b42 b49 b78 b6
  have b38 : v 38 := u4x1 h.g34.c6217 (neg2 b62) b31 b90
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b45 : ¬ v 45 := u4x1 h.g4.c433 (neg2 b38) (neg2 b40) (neg2 b47)
  have b4 : v 4 := u4x0 h.g34.c6438 b71 b78 b46
  have b3 : v 3 := u4x0 h.g33.c5790 b71 b78 b45
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d11411 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 85 ∨ v 43 ∨ v 41 ∨ ¬ v 47 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u5x1 h.g21.c3834 (neg2 b85) (neg2 b55) b41 b42
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b38 : v 38 := u4x0 h.g19.c3591 (neg2 b55) b41 b42
  have b39 : v 39 := u4x0 h.g20.c3618 (neg2 b55) b41 b42
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b45 : ¬ v 45 := u4x1 h.g4.c433 (neg2 b38) (neg2 b40) (neg2 b47)
  have b31 : ¬ v 31 := u4x2 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b38)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b32 : ¬ v 32 := u4x2 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b39)
  have b3 : v 3 := u4x0 h.g33.c5808 b31 b78 b45
  have b4 : v 4 := u4x0 h.g35.c6456 b32 b78 b46
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d11412 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 42 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u10x0 (d11406 v h) b42 (neg2 b85) b43 b33 (neg2 b47) b6 b49 (neg2 b40) (neg2 b48)
  have b55 : ¬ v 55 := u10x0 (d11411 v h) (neg2 b29) b42 (neg2 b85) b43 b41 (neg2 b47) b49 (neg2 b40) (neg2 b70)
  have b62 : ¬ v 62 := u7x0 (d11410 v h) (neg2 b84) b42 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  exact u5x5 h.g26.c4466 (neg2 b84) b49 b55 b62 (neg2 b70)

theorem d11413 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u10x0 (d11406 v h) b42 (neg2 b85) b43 b33 (neg2 b47) b6 b49 (neg2 b40) (neg2 b48)
  have b84 : ¬ v 84 := u6x0 (d11412 v h) b42 (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8343 b49 (neg2 b77) b42
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b34) (neg2 b28) (neg2 b35)
  have b20 : ¬ v 20 := u4x0 h.g2.c273 (neg2 b34) (neg2 b21) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b64 : ¬ v 64 := u5x4 h.g7.c908 (neg2 b85) b1 b56 b6
  have b26 : v 26 := u4x1 h.g12.c2410 b22 b27 b64
  have b19 : v 19 := u4x1 h.g10.c1762 b15 b20 b64
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d11414 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 62 ∨ v 29 ∨ ¬ v 84 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b42 : v 42 := u5x0 (d11413 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b71 : ¬ v 71 := u5x0 h.g5.c547 b1 b5 b6 b68
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b32 : ¬ v 32 := u7x0 (d11395 v h) b71 b78 (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d11415 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 89 ∨ v 29 ∨ v 5 ∨ ¬ v 85 ∨ v 43 ∨ v 33 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b63 : ¬ v 63 := u7x0 (d10003 v h) b29 (neg2 b76) b89 b64 b43 b6
  exact u5x5 h.g18.c3350 (neg2 b85) b29 b33 b63 (neg2 b68)

theorem d11416 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 84 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : v 42 := u5x0 (d11413 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b76 : ¬ v 76 := u8x0 (d11415 v h) b89 b29 b5 (neg2 b85) b43 b33 b6
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b62 : ¬ v 62 := u8x1 (d11414 v h) b76 b29 (neg2 b84) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g5.c655 b5 b6 b68
  exact u4x4 h.g44.c7819 (neg2 b55) b41 b75 b89

theorem d11417 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b42 : v 42 := u5x0 (d11413 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b29 : v 29 := u6x0 (d11416 v h) (neg2 b84) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b63 : ¬ v 63 := u5x0 h.g49.c8527 b49 (neg2 b77) (neg2 b84) b90
  have b62 : v 62 := u5x3 h.g26.c4466 (neg2 b84) b49 b55 (neg2 b70)
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  exact u6x6 (d11408 v h) (neg2 b50) b63 (neg2 b76) b33 b41 b6

theorem d11418 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d11401 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11403 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b42 : v 42 := u5x0 (d11413 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b84 : ¬ v 84 := u5x0 (d11417 v h) (neg2 b7) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u4x2 h.g31.c5133 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b89 : ¬ v 89 := u4x3 h.g41.c7508 (neg2 b68) b33 b84
  have b76 : ¬ v 76 := u5x2 h.g43.c7693 (neg2 b50) b6 b41 b89
  have b62 : ¬ v 62 := u4x0 h.g29.c4904 b36 b76 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b82 : ¬ v 82 := u4x0 h.g17.c3269 b33 b62 (neg2 b68)
  have b32 : ¬ v 32 := u7x0 (d11395 v h) b71 b78 (neg2 b7) (neg2 b35) (neg2 b34) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g35.c6643 b32 b82 b89
  have b61 : ¬ v 61 := u4x2 h.g16.c3137 b32 b33 (neg2 b68)
  exact u5x5 h.g25.c4277 (neg2 b77) b49 b54 b61 (neg2 b70)

theorem d11419 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 42 ∨ v 85 ∨ v 47 ∨ v 33 ∨ v 29 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b5 : v 5 := u4x1 h.g8.c1029 (neg2 b89) b63 b7
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b6 : v 6 := u4x0 h.g42.c7585 (neg2 b76) b41 b85
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b45 : ¬ v 45 := u6x0 (d10474 v h) (neg2 b6) (neg2 b34) b78 b85 (neg2 b48)
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b38 : v 38 := u4x3 h.g34.c6417 (neg2 b70) b45 b77
  have b80 : ¬ v 80 := u4x3 h.g34.c6414 (neg2 b70) b45 b77
  have b31 : v 31 := u4x1 h.g33.c5997 (neg2 b54) b82 b45
  have b21 : v 21 := u4x1 h.g11.c2175 (neg2 b84) b55 (neg2 b59)
  have b19 : v 19 := u4x0 h.g39.c7158 b33 b80 b47
  have b20 : ¬ v 20 := u4x0 h.g2.c273 (neg2 b34) (neg2 b21) (neg2 b35)
  have b90 : ¬ v 90 := u4x3 h.g42.c7640 b20 (neg2 b76) b41
  have b36 : v 36 := u6x4 (d10856 v h) b90 (neg2 b71) b7 b29 b42
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b36) (neg2 b19) (neg2 b40)
  have b83 : v 83 := u5x3 h.g29.c4825 (neg2 b59) b15 (neg2 b71) b90
  have b69 : v 69 := u4x3 h.g11.c2149 (neg2 b83) b20 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b46 : ¬ v 46 := u4x1 h.g3.c416 (neg2 b32) (neg2 b34) (neg2 b48)
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32)
  exact u4x4 h.g38.c7065 (neg2 b70) b46 b77 b39

theorem d11420 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 85 ∨ v 47 ∨ v 33 ∨ v 29 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b78 : v 78 := u10x0 (d11419 v h) b42 b85 b47 b33 b29 b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b91 : v 91 := u5x4 h.g30.c4972 (neg2 b64) b1 b29 (neg2 b78)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g40.c7310 (neg2 b61) b33 (neg2 b75) (neg2 b89)
  have b69 : v 69 := u5x4 h.g16.c3163 (neg2 b78) b29 b33 (neg2 b61)
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  exact u5x5 h.g45.c8015 (neg2 b69) b41 (neg2 b76) (neg2 b83) (neg2 b90)

theorem d11421 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 85 ∨ ¬ v 62 ∨ v 82 ∨ ¬ v 84 ∨ v 33 ∨ v 29 ∨ ¬ v 43 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b50 : ¬ v 50 := u4x2 h.g7.c891 (neg2 b84) b7 b6
  have b54 : v 54 := u5x2 h.g4.c531 (neg2 b71) b1 b6 b7
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b36 : v 36 := u8x3 (d9812 v h) b77 (neg2 b62) b85 b29 b50 b7 b6
  have b57 : ¬ v 57 := u5x0 h.g48.c8358 b7 b76 (neg2 b84) b49
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b90 : ¬ v 90 := u5x4 h.g44.c7874 (neg2 b64) b6 b77 b41
  have b32 : ¬ v 32 := u5x2 (d10150 v h) b76 (neg2 b35) b90 (neg2 b62)
  have b39 : v 39 := u4x1 h.g37.c6847 (neg2 b62) b76 b90
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d11422 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 76 ∨ ¬ v 42 ∨ v 77 ∨ v 47 ∨ v 33 ∨ v 49 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b80 : ¬ v 80 := u4x3 h.g34.c6414 (neg2 b70) b45 b77
  have b21 : v 21 := u5x1 h.g48.c8412 (neg2 b59) b76 (neg2 b84) b49
  have b19 : v 19 := u4x0 h.g39.c7158 b33 b80 b47
  exact u4x4 h.g2.c293 (neg2 b19) (neg2 b40) (neg2 b21) (neg2 b42)

theorem d11423 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 85 ∨ v 47 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b6 : v 6 := u12x0 (d11421 v h) b85 (neg2 b62) b82 (neg2 b84) b33 b29 (neg2 b43) b41 b7 b49 (neg2 b35)
  have b42 : v 42 := u9x0 (d11420 v h) b85 b47 b33 b29 b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b57 : ¬ v 57 := u5x0 h.g48.c8358 b7 b76 (neg2 b84) b49
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b45 : v 45 := u9x0 (d11422 v h) b76 (neg2 b42) b77 b47 b33 b49 (neg2 b40) (neg2 b70)
  have b36 : ¬ v 36 := u7x5 (d10431 v h) (neg2 b45) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b48)
  have b78 : v 78 := u6x3 (d10474 v h) (neg2 b45) (neg2 b6) (neg2 b34) b85 (neg2 b48)
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b91 : v 91 := u5x4 h.g30.c4975 (neg2 b64) b1 b29 b36
  have b55 : ¬ v 55 := u5x2 h.g20.c3643 (neg2 b71) b36 b41 b68
  have b69 : ¬ v 69 := u4x0 h.g45.c8009 b41 b77 (neg2 b90)
  have b56 : v 56 := u5x2 h.g8.c1064 (neg2 b91) b7 b63 (neg2 b64)
  have b61 : ¬ v 61 := u5x3 h.g16.c3145 (neg2 b78) b29 b55 b69
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  exact u4x4 h.g24.c4241 (neg2 b75) b47 b61 (neg2 b70)

theorem d11424 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 85 ∨ v 77 ∨ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b45 : ¬ v 45 := u6x0 (d10474 v h) (neg2 b6) (neg2 b34) b78 b85 (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b38 : v 38 := u4x3 h.g34.c6417 (neg2 b70) b45 b77
  have b31 : ¬ v 31 := u4x0 h.g3.c393 (neg2 b38) (neg2 b35) (neg2 b42)
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d11425 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 78 ∨ ¬ v 76 ∨ v 47 ∨ v 33 ∨ v 29 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b54 : v 54 := u4x2 h.g21.c3769 (neg2 b76) b41 b68
  have b91 : v 91 := u5x4 h.g30.c4972 (neg2 b64) b1 b29 (neg2 b78)
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b56 : v 56 := u5x2 h.g8.c1064 (neg2 b91) b7 b63 (neg2 b64)
  have b75 : v 75 := u4x2 h.g47.c8328 (neg2 b56) b49 b82
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g40.c7310 (neg2 b61) b33 (neg2 b75) (neg2 b89)
  have b69 : v 69 := u5x4 h.g16.c3163 (neg2 b78) b29 b33 (neg2 b61)
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  exact u5x5 h.g45.c8015 (neg2 b69) b41 (neg2 b76) (neg2 b83) (neg2 b90)

theorem d11426 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 47 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b42 : v 42 := u9x0 (d11420 v h) b85 b47 b33 b29 b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u12x0 (d11421 v h) b85 (neg2 b62) b82 (neg2 b84) b33 b29 (neg2 b43) b41 b7 b49 (neg2 b35)
  have b76 : v 76 := u9x0 (d11423 v h) b85 b47 b33 (neg2 b43) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b78 : v 78 := u9x0 (d11424 v h) (neg2 b6) (neg2 b42) b85 b77 b33 (neg2 b34) (neg2 b40) (neg2 b48)
  have b57 : v 57 := u10x0 (d11425 v h) (neg2 b78) (neg2 b76) b47 b33 b29 b41 b7 b49 (neg2 b70)
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  have b90 : v 90 := u5x4 h.g29.c4783 (neg2 b57) b1 b29 (neg2 b78)
  exact u5x5 h.g44.c7823 (neg2 b55) b41 (neg2 b76) b82 (neg2 b90)

theorem d11427 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b85 : v 85 := u8x0 (d11426 v h) b47 b33 (neg2 b43) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g28.c4700 b29 b82 (neg2 b85)
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b6 : v 6 := u5x3 h.g4.c531 (neg2 b71) b1 b54 b7
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b42 : v 42 := u4x1 h.g48.c8496 (neg2 b62) b76 b49
  have b45 : v 45 := u9x0 (d11422 v h) b76 (neg2 b42) b77 b47 b33 b49 (neg2 b40) (neg2 b70)
  have b59 : ¬ v 59 := u12x2 (d10693 v h) b54 (neg2 b40) b33 b47 b7 b29 (neg2 b71) (neg2 b36) (neg2 b42) (neg2 b43) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b52 : v 52 := u4x1 h.g4.c471 b3 b59 b7
  have b66 : v 66 := u4x3 h.g15.c3106 b31 b33 b59
  have b90 : v 90 := u4x3 h.g34.c6217 (neg2 b62) b38 b31
  have b15 : v 15 := u5x1 h.g28.c4646 (neg2 b52) b29 b82 (neg2 b85)
  have b20 : v 20 := u5x1 h.g44.c7928 (neg2 b66) b77 b41 (neg2 b90)
  exact u4x4 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b20) (neg2 b48)

theorem d11429 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 54 ∨ ¬ v 84 ∨ v 85 ∨ v 36 ∨ v 29 ∨ v 41 ∨ v 7 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b68 : v 68 := u5x4 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41
  have b57 : ¬ v 57 := u5x0 h.g48.c8358 b7 b76 (neg2 b84) b49
  exact u4x4 h.g15.c3044 b29 (neg2 b54) b57 (neg2 b68)

theorem d11430 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 85 ∨ v 36 ∨ ¬ v 47 ∨ v 33 ∨ v 29 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b54 : v 54 := u7x1 (d10768 v h) (neg2 b71) b7 b41 b33 b29 b36
  have b89 : v 89 := u5x4 h.g28.c4696 (neg2 b54) b29 (neg2 b71) b36
  have b6 : v 6 := u9x0 (d11429 v h) (neg2 b54) (neg2 b84) b85 b36 b29 b41 b7 b49
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b57 : ¬ v 57 := u4x3 h.g7.c897 (neg2 b84) b7 b5
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b55 : v 55 := u5x2 h.g26.c4469 (neg2 b84) b49 (neg2 b63) (neg2 b70)
  exact u5x5 h.g20.c3640 (neg2 b71) b36 (neg2 b55) (neg2 b62) b68

theorem d11431 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 85 ∨ v 36 ∨ ¬ v 47 ∨ v 33 ∨ v 29 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u10x0 (d11430 v h) b85 b36 (neg2 b47) b33 b29 b41 b7 b49 (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b89 : v 89 := u6x0 (d10777 v h) b7 b6 b29 b36 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b5 : v 5 := u4x1 h.g8.c1035 (neg2 b89) b6 b7
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b55 : ¬ v 55 := u5x2 h.g20.c3643 (neg2 b71) b36 b41 b68
  have b78 : ¬ v 78 := u5x0 h.g6.c720 b1 b55 b6 b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d11432 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u7x0 (d11427 v h) b33 (neg2 b43) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b85 : ¬ v 85 := u6x2 (d11355 v h) (neg2 b43) (neg2 b47) (neg2 b34) (neg2 b40) (neg2 b48)
  have b84 : ¬ v 84 := u10x0 (d11430 v h) b85 b36 (neg2 b47) b33 b29 b41 b7 b49 (neg2 b48)
  have b6 : v 6 := u11x0 (d11431 v h) b85 b36 (neg2 b47) b33 b29 b41 b7 b49 (neg2 b34) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b91 : v 91 := u5x4 h.g30.c4969 (neg2 b64) b1 b29 b84
  have b89 : ¬ v 89 := u5x4 h.g40.c7400 (neg2 b64) b5 b33 b84
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b77 : ¬ v 77 := u4x0 h.g25.c4281 b49 b54 (neg2 b63)
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d11433 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b33 : v 33 := u6x0 (d11432 v h) (neg2 b43) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b6 : v 6 := u4x3 h.g7.c882 (neg2 b84) b7 b55
  have b89 : v 89 := u4x3 h.g28.c4699 (neg2 b54) b29 b82
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  exact u4x4 h.g8.c1029 (neg2 b89) b5 b63 b7

theorem d11434 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11433 v h) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  have b76 : v 76 := u5x2 h.g48.c8358 (neg2 b57) b7 (neg2 b84) b49
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b85 : ¬ v 85 := u5x0 h.g7.c903 b1 b56 b63 b7
  have b42 : v 42 := u4x3 h.g21.c3780 (neg2 b76) b41 (neg2 b55)
  have b6 : v 6 := u4x0 h.g42.c7582 (neg2 b76) (neg2 b83) b85
  exact u9x9 (d11424 v h) b78 (neg2 b6) (neg2 b42) b85 b77 b33 (neg2 b34) (neg2 b40) (neg2 b48)

theorem d11435 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 84 ∨ v 43 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b36 : v 36 := u4x3 h.g31.c5121 (neg2 b70) b43 b77
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b50 : ¬ v 50 := u4x2 h.g7.c891 (neg2 b84) b7 b6
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b76 : v 76 := u5x2 h.g48.c8358 (neg2 b57) b7 (neg2 b84) b49
  have b42 : v 42 := u4x3 h.g21.c3780 (neg2 b76) b41 (neg2 b55)
  have b29 : v 29 := u7x3 (d10202 v h) (neg2 b76) (neg2 b55) b63 b6 b41 b7
  exact u4x4 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35) (neg2 b42)

theorem d11436 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 47 ∨ v 33 ∨ v 43 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 35 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b6 : v 6 := u8x0 (d11435 v h) (neg2 b84) b43 b41 b7 b49 (neg2 b35) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b57 : ¬ v 57 := u4x3 h.g7.c897 (neg2 b84) b7 b5
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b61 : v 61 := u5x3 h.g4.c543 (neg2 b71) b1 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b63 : v 63 := u5x3 h.g7.c921 (neg2 b85) b1 b5 b7
  have b82 : v 82 := u5x3 h.g27.c4584 (neg2 b50) b1 (neg2 b71) b43
  have b76 : v 76 := u4x2 h.g49.c8520 (neg2 b63) b49 (neg2 b84)
  have b55 : v 55 := u5x2 h.g26.c4469 (neg2 b84) b49 (neg2 b63) (neg2 b70)
  have b90 : v 90 := u4x3 h.g40.c7321 (neg2 b61) b33 (neg2 b82)
  exact u4x4 h.g44.c7829 (neg2 b55) b41 (neg2 b76) (neg2 b90)

theorem d11437 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 36 ∨ v 71 ∨ ¬ v 77 ∨ ¬ v 47 ∨ v 33 ∨ v 43 ∨ v 41 ∨ v 7 ∨ v 49 ∨ ¬ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : v 42 := u4x2 h.g46.c8073 b7 (neg2 b77) b49
  have b85 : v 85 := u8x4 (d10982 v h) (neg2 b34) b6 b49 (neg2 b42) b7 b36 b43
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b56 : v 56 := u5x2 h.g7.c909 (neg2 b85) b1 b6 b7
  have b61 : v 61 := u7x0 (d11383 v h) (neg2 b77) b49 (neg2 b47) (neg2 b85) b7 (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g40.c7321 (neg2 b61) b33 b90
  exact u4x4 h.g47.c8337 (neg2 b56) b49 (neg2 b77) b82

theorem d11438 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11433 v h) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u6x0 (d11434 v h) b33 b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b84 : ¬ v 84 := u9x0 (d11436 v h) (neg2 b47) b33 b43 b41 b7 b49 (neg2 b35) (neg2 b48)
  have b29 : v 29 := u4x2 h.g31.c5133 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b42 : v 42 := u4x2 h.g46.c8073 b7 (neg2 b77) b49
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b6 : v 6 := u12x0 (d11437 v h) b36 b71 (neg2 b77) (neg2 b47) b33 b43 b41 b7 b49 (neg2 b34) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g6.c735 (neg2 b78) b1 b5 b7
  have b61 : v 61 := u4x3 h.g6.c705 (neg2 b77) b7 b5
  have b62 : v 62 := u5x3 h.g6.c732 (neg2 b78) b1 b5 b7
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b76 : v 76 := u5x2 h.g29.c4902 (neg2 b62) b36 (neg2 b78) b43
  have b82 : v 82 := u5x3 h.g47.c8175 (neg2 b50) b7 (neg2 b77) b49
  have b90 : v 90 := u4x3 h.g40.c7321 (neg2 b61) b33 (neg2 b82)
  have b69 : v 69 := u4x3 h.g17.c3271 (neg2 b82) b33 (neg2 b61)
  exact u5x5 h.g45.c8012 (neg2 b69) b41 (neg2 b76) b84 (neg2 b90)

theorem d11439 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11433 v h) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b33 : v 33 := u5x0 (d11438 v h) b41 (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b5 : v 5 := u5x2 h.g5.c546 (neg2 b71) b1 (neg2 b57) b7
  have b83 : v 83 := u5x3 h.g29.c4773 (neg2 b57) b1 (neg2 b71) b43
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  exact u4x4 h.g21.c3780 (neg2 b76) b41 (neg2 b55) b42

theorem d11440 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b41 : v 41 := u4x0 (d11439 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b6 : v 6 := u7x3 (d11388 v h) (neg2 b41) (neg2 b43) b47 (neg2 b34) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c425 (neg2 b43) (neg2 b41) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b89 : ¬ v 89 := u4x0 h.g8.c1029 b5 b63 b7
  exact u5x5 h.g27.c4597 (neg2 b50) b1 b29 b36 b89

theorem d11441 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x0 (d11384 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b7 : ¬ v 7 := u4x0 (d11418 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b41 : v 41 := u4x0 (d11439 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b43 : ¬ v 43 := u4x0 (d11440 v h) (neg2 b34) (neg2 b40) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b36 : v 36 := u5x2 (d10984 v h) b42 b7 b43 b49
  have b54 : v 54 := u5x2 h.g4.c528 (neg2 b71) b1 (neg2 b57) b7
  have b29 : ¬ v 29 := u4x0 h.g3.c383 (neg2 b36) (neg2 b34) (neg2 b41)
  exact u4x4 h.g28.c4701 (neg2 b54) b29 b82 b43

theorem d11442 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 47 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 41 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b68 : ¬ v 68 := u5x4 h.g18.c3356 (neg2 b85) b29 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g28.c4700 b29 b82 (neg2 b85)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b91 : v 91 := u5x4 h.g44.c7891 (neg2 b64) b6 b34 b41
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b55 : ¬ v 55 := u4x2 h.g22.c3996 (neg2 b91) b42 b41
  have b62 : ¬ v 62 := u5x0 h.g48.c8492 b42 b76 (neg2 b84) (neg2 b91)
  have b83 : ¬ v 83 := u4x0 h.g7.c854 b6 b55 (neg2 b64)
  have b28 : v 28 := u4x1 h.g14.c2820 (neg2 b84) b55 b62
  have b61 : ¬ v 61 := u4x0 h.g29.c4889 b29 b83 (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g3.c363 (neg2 b43) (neg2 b28) (neg2 b49)
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b81 : v 81 := u4x2 h.g27.c4565 b22 b29 (neg2 b85)
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b4 : v 4 := u8x7 (d10149 v h) b27 b77 b75 (neg2 b81) b22 b34 b41
  exact u6x6 (d9010 v h) b55 (neg2 b4) b62 (neg2 b84) (neg2 b81) (neg2 b88)

theorem d11443 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 42 ∨ v 29 ∨ v 47 ∨ v 90 ∨ ¬ v 85 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  exact u5x5 h.g27.c4574 (neg2 b50) b1 b75 b82 (neg2 b85)

theorem d11444 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 33 ∨ v 47 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b36 : v 36 := u3x2 (d10810 v h) b29 (neg2 b85)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b35 : v 35 := u8x0 (d11443 v h) b42 b29 b47 b90 (neg2 b85) b34 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b82 : v 82 := u5x3 h.g27.c4592 (neg2 b50) b1 b29 (neg2 b85)
  exact u4x4 h.g41.c7548 (neg2 b70) b47 b77 (neg2 b82)

theorem d11445 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 36 ∨ v 35 ∨ v 47 ∨ v 90 ∨ ¬ v 85 ∨ v 41 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  exact u5x5 h.g27.c4580 (neg2 b50) b1 b75 b36 (neg2 b85)

theorem d11446 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : v 33 := u8x0 (d11442 v h) b47 b6 (neg2 b49) (neg2 b43) b41 b34 (neg2 b48)
  have b29 : v 29 := u10x0 (d11444 v h) (neg2 b33) b47 b6 (neg2 b49) (neg2 b43) b41 (neg2 b7) b34 (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b42 : v 42 := u8x0 (d11445 v h) b36 b35 b47 b90 (neg2 b85) b41 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b89 : v 89 := u5x4 h.g43.c7696 (neg2 b50) b6 b34 b82
  have b75 : v 75 := u5x2 h.g27.c4574 (neg2 b50) b1 b82 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  exact u5x5 h.g42.c7553 (neg2 b70) b47 (neg2 b75) b84 (neg2 b89)

theorem d11447 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b47 : v 47 := u7x0 (d11446 v h) (neg2 b49) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  exact u4x4 h.g18.c3465 (neg2 b89) b33 b34 b35

theorem d11448 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 29 ∨ ¬ v 62 ∨ v 63 ∨ v 82 ∨ ¬ v 84 ∨ v 33 ∨ v 90 ∨ v 6 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b50 : ¬ v 50 := u6x0 (d11408 v h) b63 (neg2 b76) b33 b41 b6
  have b36 : v 36 := u4x0 h.g19.c3528 b50 b41 b42
  have b46 : ¬ v 46 := u6x0 (d10784 v h) (neg2 b62) (neg2 b29) b90 (neg2 b36) (neg2 b43)
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b32 : v 32 := u4x1 h.g36.c6645 (neg2 b54) b82 b46
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d11449 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 6 ∨ v 47 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b29 : v 29 := u11x4 (d11389 v h) b33 (neg2 b84) (neg2 b85) b41 b47 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b42 : v 42 := u13x0 (d11448 v h) (neg2 b29) (neg2 b62) b63 b82 (neg2 b84) b33 b90 b6 b49 (neg2 b43) b41 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  exact u6x6 (d11408 v h) (neg2 b50) b63 (neg2 b76) b33 b41 b6

theorem d11450 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 6 ∨ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b35 : ¬ v 35 := u9x7 (d11391 v h) b41 b29 (neg2 b70) b47 b6 (neg2 b7) b49 (neg2 b40)
  have b84 : ¬ v 84 := u5x0 (d11347 v h) b29 b49 (neg2 b85) b35
  have b42 : v 42 := u8x1 (d11443 v h) b35 b29 b47 b90 (neg2 b85) b34 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  exact u7x7 (d11348 v h) b6 (neg2 b61) b68 b29 b5 b47 (neg2 b85)

theorem d11451 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 29 ∨ ¬ v 33 ∨ v 90 ∨ ¬ v 85 ∨ v 6 ∨ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b35 : v 35 := u8x2 (d11445 v h) b42 b36 b47 b90 (neg2 b85) b41 (neg2 b70)
  have b77 : ¬ v 77 := u5x2 (d9286 v h) b49 b42 b36 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b78 : v 78 := u6x0 (d11352 v h) (neg2 b29) b5 b47 (neg2 b85) (neg2 b40)
  exact u5x5 h.g6.c727 (neg2 b78) b1 (neg2 b50) b6 b69

theorem d11452 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 47 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b33 : v 33 := u10x0 (d11449 v h) b6 b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u9x0 (d11450 v h) b6 b47 b49 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b42 : v 42 := u12x0 (d11451 v h) (neg2 b29) (neg2 b33) b90 (neg2 b85) b6 b47 b49 b41 (neg2 b7) (neg2 b40) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  exact u10x10 (d10331 v h) b41 b64 b34 b49 b6 (neg2 b43) b35 (neg2 b29) b36 (neg2 b70)

theorem d11454 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 83 ∨ ¬ v 89 ∨ v 55 ∨ ¬ v 5 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : v 21 := u4x1 h.g11.c2175 (neg2 b84) b55 (neg2 b59)
  have b19 : v 19 := u5x1 h.g39.c7265 (neg2 b59) b33 b83 (neg2 b89)
  exact u4x4 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7) (neg2 b21)

theorem d11455 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 36 ∨ ¬ v 89 ∨ v 55 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 64 ∨ v 33 ∨ ¬ v 6 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b59 : ¬ v 59 := u8x0 (d11454 v h) b83 (neg2 b89) b55 (neg2 b5) (neg2 b84) b33 (neg2 b7)
  have b45 : v 45 := u4x0 h.g23.c4079 b47 b59 (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  exact u5x5 h.g34.c6253 (neg2 b64) b3 b77 b38 b91

theorem d11456 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 42 ∨ v 29 ∨ ¬ v 6 ∨ v 47 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b5 : v 5 := u8x7 (d10268 v h) (neg2 b62) b34 (neg2 b84) b49 b41 b29 b42
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b85 : ¬ v 85 := u4x3 h.g28.c4700 (neg2 b54) b29 b82
  have b36 : v 36 := u4x1 h.g30.c4921 (neg2 b62) b29 b90
  have b91 : v 91 := u15x0 (d11455 v h) (neg2 b36) (neg2 b89) b55 b77 (neg2 b5) (neg2 b64) b33 (neg2 b6) b47 (neg2 b43) b41 (neg2 b7) b34 (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8331 (neg2 b56) b49 (neg2 b84)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b47
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b81 : v 81 := u6x2 (d9854 v h) b74 (neg2 b5) b47 b49 (neg2 b7)
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b88 : ¬ v 88 := u5x4 h.g37.c6899 (neg2 b64) b4 b77 (neg2 b81)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  exact u4x4 h.g43.c7675 b27 b34 b41 b88

theorem d11457 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 33 ∨ v 42 ∨ v 29 ∨ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u5x1 (d9761 v h) b49 b42 (neg2 b84) (neg2 b70)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  exact u8x8 (d10268 v h) (neg2 b62) b34 (neg2 b84) b49 b41 b29 b42 b5

theorem d11458 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 42 ∨ ¬ v 70 ∨ v 29 ∨ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : ¬ v 84 := u10x0 (d11457 v h) (neg2 b33) b42 b29 b47 b49 b41 (neg2 b7) b34 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  exact u5x5 h.g30.c4969 (neg2 b64) b1 b29 b84 b91

theorem d11459 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 29 ∨ ¬ v 6 ∨ v 47 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b33 : v 33 := u11x0 (d11456 v h) b42 b29 (neg2 b6) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b48)
  exact u9x9 (d11458 v h) (neg2 b33) b42 (neg2 b70) b29 b47 b49 b41 (neg2 b7) b34

theorem d11460 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ ¬ v 42 ∨ v 29 ∨ v 47 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b89 : ¬ v 89 := u4x0 h.g8.c1028 b5 b63 (neg2 b64)
  have b69 : v 69 := u5x4 h.g16.c3166 (neg2 b78) b29 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b50 : ¬ v 50 := u5x0 h.g27.c4594 b1 b29 (neg2 b78) b89
  have b90 : ¬ v 90 := u4x3 h.g45.c8027 (neg2 b69) b41 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b36 : v 36 := u4x0 h.g19.c3527 b50 b41 (neg2 b69)
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b38 : v 38 := u4x1 h.g34.c6199 (neg2 b62) b76 b90
  have b77 : ¬ v 77 := u5x0 h.g25.c4295 b49 b47 b61 (neg2 b70)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  exact u9x9 (d11422 v h) b45 b76 (neg2 b42) b77 b47 b33 b49 (neg2 b40) (neg2 b70)

theorem d11461 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 35 ∨ ¬ v 42 ∨ v 29 ∨ ¬ v 6 ∨ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u5x3 (d11347 v h) (neg2 b84) b29 b49 b35
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  have b36 : v 36 := u11x5 (d11321 v h) b77 b56 (neg2 b6) (neg2 b42) b49 b47 (neg2 b7) b35 (neg2 b40) (neg2 b70)
  exact u11x11 (d11315 v h) b77 (neg2 b42) b49 (neg2 b36) b47 b85 b41 (neg2 b7) b35 (neg2 b40) (neg2 b70)

theorem d11462 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 85 ∨ v 78 ∨ ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 7 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c394 (neg2 b39) (neg2 b33) (neg2 b40)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d11463 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 56 ∨ v 75 ∨ v 84 ∨ ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u4x2 h.g34.c6429 (neg2 b70) b45 b84
  have b38 : v 38 := u4x3 h.g33.c6039 (neg2 b56) b45 b75
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33) (neg2 b40)

theorem d11464 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 39 ∨ v 85 ∨ v 78 ∨ v 90 ∨ ¬ v 55 ∨ ¬ v 61 ∨ v 75 ∨ v 84 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 6 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b46 : v 46 := u4x3 h.g36.c6660 (neg2 b55) b39 b75
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b32 : v 32 := u4x2 h.g37.c6865 (neg2 b62) b39 b90
  have b76 : v 76 := u4x2 h.g37.c6847 (neg2 b62) b39 b90
  have b68 : v 68 := u5x4 h.g21.c3775 (neg2 b76) b41 (neg2 b55) (neg2 b62)
  have b91 : v 91 := u5x4 h.g45.c7990 (neg2 b68) b34 (neg2 b76) b41
  have b56 : v 56 := u5x2 h.g19.c3497 (neg2 b91) b35 (neg2 b61) (neg2 b68)
  have b45 : v 45 := u7x0 (d11463 v h) (neg2 b56) b75 b84 (neg2 b33) (neg2 b40) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b45) (neg2 b32) (neg2 b46)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d11465 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ v 90 ∨ ¬ v 55 ∨ ¬ v 61 ∨ v 75 ∨ v 84 ∨ ¬ v 33 ∨ ¬ v 42 ∨ ¬ v 6 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b39 : ¬ v 39 := u7x0 (d11462 v h) b85 b78 (neg2 b33) (neg2 b42) (neg2 b7) (neg2 b40)
  have b46 : v 46 := u4x3 h.g36.c6660 (neg2 b55) b39 b75
  have b88 : ¬ v 88 := u4x3 h.g36.c6659 (neg2 b55) b39 b75
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b62 : ¬ v 62 := u15x0 (d11464 v h) b39 b85 b78 b90 (neg2 b55) (neg2 b61) b75 b84 b35 (neg2 b33) (neg2 b6) b41 (neg2 b40) (neg2 b48)
  have b69 : ¬ v 69 := u4x3 h.g20.c3617 b39 (neg2 b55) b41
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b81 : ¬ v 81 := u5x0 h.g6.c811 b4 b5 b62 b69
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  exact u4x4 h.g46.c8157 b28 b35 b81 b49

theorem d11466 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b42 : v 42 := u10x0 (d11459 v h) b29 (neg2 b6) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u11x0 (d11460 v h) b5 (neg2 b42) b29 b47 b49 (neg2 b43) b41 b34 (neg2 b40) (neg2 b70)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b84 : ¬ v 84 := u11x0 (d11461 v h) b35 (neg2 b42) b29 (neg2 b6) b47 b49 b41 (neg2 b7) (neg2 b40) (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b36 : v 36 := u4x2 h.g29.c4894 (neg2 b61) b29 b90
  have b85 : v 85 := u15x0 (d11465 v h) b78 b90 (neg2 b55) (neg2 b61) b75 b84 (neg2 b33) (neg2 b42) (neg2 b6) b49 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b82 : v 82 := u5x3 h.g27.c4592 (neg2 b50) b1 b29 (neg2 b85)
  have b56 : v 56 := u5x2 h.g17.c3339 (neg2 b85) b29 b34 b35
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b62 : v 62 := u4x2 h.g26.c4430 (neg2 b82) b47 (neg2 b70)
  have b45 : v 45 := u7x0 (d11463 v h) (neg2 b56) b75 b84 (neg2 b33) (neg2 b40) (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g21.c3769 b41 b54 b68
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  exact u4x4 h.g34.c6199 (neg2 b62) b38 b76 b90

theorem d11467 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 90 ∨ ¬ v 54 ∨ v 77 ∨ ¬ v 62 ∨ v 82 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : ¬ v 46 := u6x0 (d10784 v h) (neg2 b62) (neg2 b29) b90 (neg2 b36) (neg2 b43)
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b32 : v 32 := u4x1 h.g36.c6645 (neg2 b54) b82 b46
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d11470 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 50 ∨ v 36 ∨ v 55 ∨ v 77 ∨ v 33 ∨ v 47 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b75 : v 75 := u5x2 h.g27.c4574 (neg2 b50) b1 b82 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b47
  exact u4x4 h.g17.c3283 (neg2 b83) b34 b55 b69

theorem d11471 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 75 ∨ ¬ v 50 ∨ ¬ v 54 ∨ ¬ v 35 ∨ v 82 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : v 31 := u4x1 h.g33.c5997 (neg2 b54) b82 b45
  have b3 : v 3 := u5x1 h.g33.c5871 (neg2 b50) b75 b82 b45
  exact u4x4 h.g0.c78 (neg2 b3) (neg2 b31) (neg2 b7) (neg2 b35)

theorem d11472 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 50 ∨ v 68 ∨ ¬ v 54 ∨ ¬ v 35 ∨ v 82 ∨ ¬ v 84 ∨ ¬ v 6 ∨ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b45 : v 45 := u7x0 (d11471 v h) b75 (neg2 b50) (neg2 b54) (neg2 b35) b82 (neg2 b7)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b73 : ¬ v 73 := u5x0 h.g5.c586 b3 (neg2 b50) b61 b68
  have b87 : ¬ v 87 := u5x4 h.g33.c5870 (neg2 b50) b3 b75 b82
  have b21 : v 21 := u4x0 h.g46.c8115 b73 (neg2 b84) b49
  have b20 : v 20 := u4x0 h.g42.c7648 b34 b41 b87
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d11473 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ v 85 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c74 (neg2 b30) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u4x1 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b38)
  exact u4x4 h.g31.c5146 b2 b71 b37 b85

theorem d11474 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 44 ∨ ¬ v 37 ∨ ¬ v 19 ∨ v 73 ∨ v 80 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b18 : ¬ v 18 := u4x0 h.g2.c289 (neg2 b39) (neg2 b19) (neg2 b40)
  have b46 : v 46 := u4x3 h.g35.c6492 b18 b73 b80
  exact u4x4 h.g4.c428 (neg2 b37) (neg2 b44) (neg2 b39) (neg2 b46)

theorem d11475 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 85 ∨ v 71 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d11476 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ ¬ v 39 ∨ ¬ v 75 ∨ ¬ v 56 ∨ v 85 ∨ v 71 ∨ v 68 ∨ v 90 ∨ ¬ v 54 ∨ v 77 ∨ ¬ v 62 ∨ ¬ v 35 ∨ v 82 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b38 : v 38 := u4x3 h.g34.c6417 (neg2 b70) b45 b77
  have b80 : ¬ v 80 := u4x3 h.g34.c6414 (neg2 b70) b45 b77
  have b31 : v 31 := u4x1 h.g33.c5997 (neg2 b54) b82 b45
  have b73 : ¬ v 73 := u4x2 h.g33.c6042 (neg2 b56) b45 b82
  have b19 : v 19 := u4x1 h.g11.c1948 (neg2 b75) (neg2 b59) b68
  have b30 : ¬ v 30 := u7x0 (d11473 v h) (neg2 b31) (neg2 b38) b85 b71 (neg2 b35) (neg2 b7)
  have b37 : v 37 := u4x1 h.g32.c5569 (neg2 b62) b30 b90
  have b44 : v 44 := u4x1 h.g32.c5403 (neg2 b56) b30 b82
  exact u7x7 (d11474 v h) (neg2 b39) (neg2 b44) (neg2 b37) (neg2 b19) b73 b80 (neg2 b40)

theorem d11477 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 39 ∨ v 85 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c74 (neg2 b30) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u4x1 h.g3.c386 (neg2 b30) (neg2 b32) (neg2 b39)
  exact u4x4 h.g31.c5146 b2 b71 b37 b85

theorem d11478 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 42 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b68 : ¬ v 68 := u5x4 h.g18.c3455 (neg2 b89) b33 (neg2 b54) b34
  have b36 : ¬ v 36 := u9x0 (d11467 v h) b90 (neg2 b54) b77 (neg2 b62) b82 (neg2 b29) (neg2 b43) (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b85 : ¬ v 85 := u9x0 (d11470 v h) (neg2 b50) b36 b55 b77 b33 b47 b34 (neg2 b70)
  have b61 : v 61 := u14x0 (d11472 v h) (neg2 b50) b68 (neg2 b54) (neg2 b35) b82 (neg2 b84) (neg2 b6) b47 b49 b41 (neg2 b7) b34 (neg2 b48)
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8331 (neg2 b56) b49 (neg2 b84)
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b45 : v 45 := u17x0 (d11476 v h) (neg2 b39) (neg2 b75) (neg2 b56) b85 b71 b68 b90 (neg2 b54) b77 (neg2 b62) (neg2 b35) b82 b47 (neg2 b7) (neg2 b40) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : v 38 := u4x2 h.g33.c5794 b3 b71 b85
  have b46 : ¬ v 46 := u4x3 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39)
  have b32 : v 32 := u4x1 h.g36.c6645 (neg2 b54) b82 b46
  have b30 : ¬ v 30 := u7x0 (d11477 v h) (neg2 b32) (neg2 b39) b85 b71 (neg2 b35) (neg2 b7)
  have b37 : v 37 := u4x1 h.g32.c5569 (neg2 b62) b30 b90
  have b44 : v 44 := u4x1 h.g32.c5403 (neg2 b56) b30 b82
  exact u4x4 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38) (neg2 b45)

theorem d11479 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 84 ∨ v 42 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b33 : v 33 := u8x0 (d11478 v h) b42 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b35 : v 35 := u5x1 (d9761 v h) b49 b42 (neg2 b84) (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b32 : ¬ v 32 := u7x0 (d10647 v h) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b88 : ¬ v 88 := u8x7 (d9358 v h) b41 b34 b5 b32 b42 (neg2 b76) b71
  have b68 : ¬ v 68 := u4x3 h.g16.c3131 b32 (neg2 b54) b34
  have b67 : v 67 := u4x3 h.g16.c3130 b32 (neg2 b54) b34
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b91 : v 91 := u5x4 h.g30.c5038 (neg2 b67) b22 b77 b36
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b75 : v 75 := u4x2 h.g47.c8331 (neg2 b56) b49 (neg2 b84)
  have b45 : v 45 := u17x0 (d11476 v h) (neg2 b39) (neg2 b75) (neg2 b56) b85 b71 b68 b90 (neg2 b54) b77 (neg2 b62) (neg2 b35) b82 b47 (neg2 b7) (neg2 b40) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c432 (neg2 b45) (neg2 b39) (neg2 b46)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d11480 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 42 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b33 : v 33 := u8x0 (d11478 v h) b42 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u5x1 (d9761 v h) b49 b42 (neg2 b84) (neg2 b70)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b85 : v 85 := u9x0 (d11479 v h) (neg2 b84) b42 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b75 : v 75 := u5x2 h.g27.c4574 (neg2 b50) b1 b82 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b31 : v 31 := u4x1 h.g34.c6184 (neg2 b61) b83 b90
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  exact u4x4 h.g33.c5796 b3 b71 b38 b45

theorem d11481 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b33 : v 33 := u8x0 (d11478 v h) b42 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b84 : ¬ v 84 := u8x0 (d11480 v h) b42 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b62 : ¬ v 62 := u4x0 h.g48.c8505 b42 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b35 : v 35 := u4x1 h.g48.c8487 (neg2 b61) b42 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b45 : v 45 := u7x0 (d11471 v h) b75 (neg2 b50) (neg2 b54) (neg2 b35) b82 (neg2 b7)
  have b87 : v 87 := u4x3 h.g42.c7648 b20 b34 b41
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  exact u4x4 h.g33.c5996 (neg2 b54) b31 b82 (neg2 b87)

theorem d11482 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 90 ∨ v 77 ∨ v 33 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u7x0 (d11481 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b76 : v 76 := u5x2 h.g29.c4900 (neg2 b62) b36 (neg2 b78) b90
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b54 : v 54 := u4x2 h.g21.c3769 (neg2 b76) b41 b68
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b46 : v 46 := u4x3 h.g36.c6645 (neg2 b54) b32 b82
  have b88 : ¬ v 88 := u4x3 h.g35.c6644 (neg2 b54) b32 b82
  have b26 : v 26 := u4x0 h.g39.c7185 b33 b81 b47
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b91 : v 91 := u5x4 h.g30.c5038 (neg2 b67) b22 b77 b36
  have b56 : v 56 := u5x2 h.g15.c3008 (neg2 b91) b28 b63 (neg2 b67)
  have b75 : v 75 := u4x2 h.g47.c8331 (neg2 b56) b49 (neg2 b84)
  have b45 : v 45 := u17x0 (d11476 v h) (neg2 b39) (neg2 b75) (neg2 b56) b85 b71 b68 b90 (neg2 b54) b77 (neg2 b62) (neg2 b35) b82 b47 (neg2 b7) (neg2 b40) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : ¬ v 38 := u4x0 h.g4.c432 (neg2 b45) (neg2 b39) (neg2 b46)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d11483 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 77 ∨ v 36 ∨ v 63 ∨ v 33 ∨ v 5 ∨ v 47 ∨ v 41 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b64 : ¬ v 64 := u5x4 h.g7.c920 (neg2 b85) b1 b5 b63
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  exact u9x9 (d11470 v h) (neg2 b85) (neg2 b50) b36 b55 b77 b33 b47 b34 (neg2 b70)

theorem d11484 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 33 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u7x0 (d11481 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b63 : ¬ v 63 := u4x3 h.g26.c4488 (neg2 b84) b49 b47
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b85 : ¬ v 85 := u10x0 (d11483 v h) b77 b36 b63 b33 b5 b47 b41 b34 (neg2 b70)
  have b90 : v 90 := u10x1 (d11482 v h) b85 b77 b33 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g43.c7811 b34 b41 (neg2 b90)
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b83 : ¬ v 83 := u4x0 (d10184 v h) (neg2 b90) b34 b41
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b61 : ¬ v 61 := u6x0 (d10765 v h) b47 (neg2 b40) b83 (neg2 b42) b49
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b74 : v 74 := u4x1 h.g46.c8142 b28 (neg2 b84) b49
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  exact u5x5 h.g5.c622 (neg2 b74) b4 b5 b61 b68

theorem d11485 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : v 42 := u7x0 (d11481 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b36 : ¬ v 36 := u4x1 h.g3.c384 (neg2 b29) (neg2 b35) (neg2 b42)
  have b77 : v 77 := u8x0 (d11484 v h) b33 b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b21 : v 21 := u4x0 h.g46.c8124 (neg2 b77) (neg2 b84) b49
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b83 : v 83 := u4x2 h.g40.c7320 (neg2 b61) b33 b47
  have b68 : ¬ v 68 := u5x4 h.g17.c3299 (neg2 b83) b34 b33 (neg2 b61)
  have b90 : ¬ v 90 := u4x3 h.g42.c7646 b20 b34 (neg2 b83)
  have b76 : ¬ v 76 := u4x0 h.g11.c1978 b20 b19 b68
  exact u5x5 h.g29.c4900 (neg2 b62) b36 b76 (neg2 b78) b90

theorem d11486 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 36 ∨ v 35 ∨ ¬ v 42 ∨ ¬ v 6 ∨ v 47 ∨ v 49 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  exact u11x11 (d11321 v h) b77 b56 (neg2 b6) (neg2 b42) b49 b36 b47 (neg2 b7) b35 (neg2 b40) (neg2 b70)

theorem d11487 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : v 6 := u9x0 (d11452 v h) b47 b49 (neg2 b43) b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u7x0 (d11466 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u7x0 (d11481 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u7x0 (d11485 v h) b47 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b36 : ¬ v 36 := u4x1 h.g3.c382 (neg2 b29) (neg2 b33) (neg2 b40)
  have b84 : ¬ v 84 := u10x0 (d11486 v h) b36 b35 (neg2 b42) (neg2 b6) b47 b49 (neg2 b7) (neg2 b40) (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  exact u4x4 h.g8.c1028 (neg2 b89) b5 b63 (neg2 b64)

theorem d11488 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 82 ∨ v 90 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 47 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : v 37 := u4x1 h.g32.c5569 (neg2 b62) b30 b90
  have b44 : v 44 := u4x3 h.g32.c5349 (neg2 b54) b30 b82
  exact u4x4 h.g4.c429 (neg2 b37) (neg2 b44) (neg2 b40) (neg2 b47)

theorem d11489 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 33 ∨ v 42 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b62 : v 62 := u5x3 h.g26.c4466 (neg2 b84) b49 b55 (neg2 b70)
  have b63 : ¬ v 63 := u5x3 h.g26.c4469 (neg2 b84) b49 b55 (neg2 b70)
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8502 (neg2 b62) b42 (neg2 b84) b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b6 : v 6 := u6x5 (d11408 v h) (neg2 b50) b63 (neg2 b76) b33 b41
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b68 : ¬ v 68 := u5x4 h.g18.c3455 (neg2 b89) b33 (neg2 b54) b34
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b29 : v 29 := u4x2 h.g30.c4921 (neg2 b62) b36 b90
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b82 : ¬ v 82 := u4x2 h.g38.c7106 b5 b33 (neg2 b89)
  have b30 : v 30 := u7x0 (d11488 v h) b82 b90 (neg2 b54) (neg2 b62) (neg2 b47) (neg2 b40)
  have b2 : ¬ v 2 := u4x0 h.g0.c74 (neg2 b30) (neg2 b7) (neg2 b35)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b79 : ¬ v 79 := u4x2 h.g31.c5145 b2 b71 b44
  have b72 : ¬ v 72 := u5x2 h.g32.c5232 (neg2 b50) b2 b82 b44
  have b75 : v 75 := u5x2 h.g32.c5223 (neg2 b50) b2 b82 b44
  have b12 : v 12 := u4x0 h.g38.c7130 b33 b79 (neg2 b89)
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b83 : v 83 := u5x3 h.g40.c7309 (neg2 b61) b33 (neg2 b75) b90
  have b8 : ¬ v 8 := u4x0 h.g1.c214 (neg2 b43) (neg2 b12) (neg2 b47)
  have b69 : v 69 := u4x3 h.g17.c3283 (neg2 b83) b34 b55
  have b85 : ¬ v 85 := u4x3 h.g26.c4493 b8 b72 b79
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b32 : ¬ v 32 := u7x1 (d11477 v h) (neg2 b30) (neg2 b39) b85 b71 (neg2 b35) (neg2 b7)
  exact u4x4 h.g36.c6699 (neg2 b56) b46 b32 b82

theorem d11490 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 90 ∨ v 38 ∨ ¬ v 45 ∨ v 36 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u4x2 h.g34.c6217 (neg2 b62) b38 b90
  have b29 : v 29 := u4x2 h.g30.c4921 (neg2 b62) b36 b90
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d11491 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 90 ∨ v 3 ∨ v 5 ∨ v 38 ∨ v 33 ∨ ¬ v 50 ∨ v 36 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  have b61 : ¬ v 61 := u4x0 h.g34.c6190 b31 b38 b90
  have b85 : v 85 := u4x3 h.g33.c5812 b3 b31 b38
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  exact u5x5 h.g27.c4580 (neg2 b50) b1 b75 b36 (neg2 b85)

theorem d11492 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 4 ∨ v 39 ∨ ¬ v 46 ∨ ¬ v 45 ∨ v 36 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u4x0 h.g3.c401 (neg2 b43) (neg2 b31) (neg2 b45)
  have b32 : ¬ v 32 := u4x2 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b46)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d11493 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 39 ∨ v 38 ∨ v 77 ∨ v 84 ∨ v 33 ∨ ¬ v 50 ∨ v 36 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b31 : ¬ v 31 := u7x0 (d11492 v h) b4 b39 (neg2 b46) (neg2 b45) b36 (neg2 b43)
  have b66 : v 66 := u4x3 h.g15.c3112 b31 b33 b34
  have b85 : v 85 := u4x3 h.g33.c5812 b3 b31 b38
  have b90 : v 90 := u9x1 (d11491 v h) b31 b3 b5 b38 b33 (neg2 b50) b36 b34
  have b15 : v 15 := u5x1 h.g30.c5012 (neg2 b66) b77 b36 (neg2 b85)
  have b20 : v 20 := u5x1 h.g44.c7922 (neg2 b66) b77 b84 (neg2 b90)
  exact u4x4 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b20) (neg2 b48)

theorem d11494 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 84 ∨ v 33 ∨ v 42 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b44 : v 44 := u4x1 h.g32.c5763 (neg2 b70) b77 b84
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b6 : ¬ v 6 := u12x0 (d11493 v h) b39 b38 b77 b84 b33 (neg2 b50) b36 (neg2 b47) (neg2 b43) b34 (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b62 : ¬ v 62 := u6x0 (d11490 v h) b90 b38 (neg2 b45) b36 (neg2 b43)
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b79 : ¬ v 79 := u5x0 h.g16.c3169 b30 b55 b62 b69
  have b65 : v 65 := u4x3 h.g15.c3085 b30 b33 b34
  have b12 : v 12 := u4x0 h.g38.c7130 b33 b79 (neg2 b89)
  have b8 : v 8 := u5x1 h.g30.c4979 (neg2 b65) b77 b84 (neg2 b85)
  exact u4x4 h.g1.c214 (neg2 b8) (neg2 b43) (neg2 b12) (neg2 b47)

theorem d11495 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 42 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b84 : ¬ v 84 := u8x0 (d11489 v h) b33 b42 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u9x0 (d11494 v h) b84 b33 b42 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g48.c8505 b42 (neg2 b77) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8343 b49 (neg2 b77) b42
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b85 : ¬ v 85 := u5x4 (d9286 v h) b49 b42 (neg2 b77) b36
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b78 : ¬ v 78 := u5x0 h.g6.c730 b1 b5 b62 b69
  exact u4x4 h.g38.c7103 b5 b33 b78 (neg2 b89)

theorem d11496 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 5 ∨ v 29 ∨ v 55 ∨ v 42 ∨ v 49 ∨ v 41 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : v 62 := u5x3 h.g26.c4466 (neg2 b84) b49 b55 (neg2 b70)
  exact u8x8 (d10268 v h) (neg2 b62) b34 (neg2 b84) b49 b41 b29 b42 b5

theorem d11497 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d11498 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b33 : v 33 := u7x0 (d11495 v h) b42 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b89 : v 89 := u5x4 h.g27.c4597 (neg2 b50) b1 b29 b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b84 : ¬ v 84 := u9x0 (d11496 v h) b5 b29 b55 b42 b49 b41 b34 (neg2 b70)
  have b45 : ¬ v 45 := u7x0 (d11497 v h) (neg2 b6) b85 (neg2 b33) (neg2 b47) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u4x2 h.g34.c6411 (neg2 b70) b45 b84
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b64 : ¬ v 64 := u4x3 h.g8.c1028 (neg2 b89) b5 b63
  exact u4x4 h.g15.c3049 b29 (neg2 b54) b34 b64

theorem d11499 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 90 ∨ v 85 ∨ ¬ v 6 ∨ v 77 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b76 : v 76 := u5x2 h.g29.c4900 (neg2 b62) b36 (neg2 b78) b90
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g36.c6645 b32 b82 b46
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d11500 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 78 ∨ ¬ v 84 ∨ v 5 ∨ v 36 ∨ v 49 ∨ v 41 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b69 : v 69 := u5x4 h.g6.c730 (neg2 b78) b1 b5 b62
  exact u4x4 h.g19.c3536 b36 (neg2 b55) b41 (neg2 b69)

theorem d11501 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 6 ∨ v 77 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b62 : v 62 := u8x0 (d11500 v h) (neg2 b78) (neg2 b84) b5 b36 b49 b41 (neg2 b70)
  have b90 : v 90 := u12x1 (d11499 v h) (neg2 b62) b85 (neg2 b6) b77 (neg2 b35) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b55 : ¬ v 55 := u4x0 h.g44.c7838 b41 b34 (neg2 b90)
  have b69 : ¬ v 69 := u4x0 h.g45.c8027 b41 b34 (neg2 b90)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g6.c715 (neg2 b78) b1 b55 b69
  exact u4x4 h.g12.c2406 b22 b26 b57 b28

theorem d11502 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d11503 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 77 ∨ ¬ v 84 ∨ v 33 ∨ v 5 ∨ ¬ v 42 ∨ v 36 ∨ v 49 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b64 : ¬ v 64 := u5x0 h.g30.c4958 b1 b77 b36 (neg2 b85)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b62 : v 62 := u5x3 h.g26.c4465 (neg2 b84) b49 b55 b69
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b76 : v 76 := u5x2 h.g29.c4898 (neg2 b62) b36 b83 (neg2 b85)
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b54 : v 54 := u4x2 h.g21.c3769 (neg2 b76) b41 b68
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  exact u4x4 h.g40.c7318 (neg2 b61) b33 b83 b90

theorem d11504 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 84 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b85 : ¬ v 85 := u12x0 (d11503 v h) b77 (neg2 b84) b33 b5 (neg2 b42) b36 b49 (neg2 b43) b41 (neg2 b7) b34
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  exact u10x10 (d11501 v h) b85 (neg2 b6) b77 (neg2 b84) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)

theorem d11505 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 20 ∨ v 19 ∨ ¬ v 84 ∨ v 33 ∨ v 5 ∨ ¬ v 42 ∨ v 36 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b90 : ¬ v 90 := u4x3 h.g42.c7649 b20 b34 b41
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b62 : v 62 := u8x0 (d11500 v h) (neg2 b78) (neg2 b84) b5 b36 b49 b41 (neg2 b70)
  have b76 : v 76 := u5x2 h.g29.c4900 (neg2 b62) b36 (neg2 b78) b90
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b68 : v 68 := u4x3 h.g11.c1978 (neg2 b76) b20 b19
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  exact u4x4 h.g16.c3140 b32 b33 b34 (neg2 b68)

theorem d11506 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 19 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 33 ∨ v 5 ∨ ¬ v 42 ∨ v 36 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x0 h.g49.c8529 b49 (neg2 b77) (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8151 (neg2 b77) (neg2 b84) b49
  have b14 : v 14 := u4x0 h.g46.c8097 (neg2 b77) (neg2 b84) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8340 b49 (neg2 b77) (neg2 b84)
  have b21 : v 21 := u4x0 h.g46.c8124 (neg2 b77) (neg2 b84) b49
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b88 : v 88 := u4x3 h.g43.c7675 b27 b34 b41
  have b85 : v 85 := u13x0 (d11505 v h) b20 b19 (neg2 b84) b33 b5 (neg2 b42) b36 b49 b41 (neg2 b7) b34 (neg2 b70)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b64 : ¬ v 64 := u5x4 h.g7.c902 (neg2 b85) b1 b56 b63
  have b8 : v 8 := u10x5 (d9534 v h) (neg2 b6) b5 (neg2 b7) b64 (neg2 b14) (neg2 b77) b36 (neg2 b88) (neg2 b85)
  exact u4x4 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14) (neg2 b35)

theorem d11507 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u4x1 h.g17.c3330 (neg2 b84) b33 b34
  have b77 : v 77 := u8x0 (d11504 v h) (neg2 b84) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b21 : v 21 := u4x0 h.g46.c8124 (neg2 b77) (neg2 b84) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8340 b49 (neg2 b77) (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8151 (neg2 b77) (neg2 b84) b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8529 b49 (neg2 b77) (neg2 b84)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b6 : ¬ v 6 := u13x0 (d11506 v h) b19 (neg2 b77) (neg2 b84) b33 b5 (neg2 b42) b36 b49 b41 (neg2 b7) b34 (neg2 b70)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b67 : ¬ v 67 := u5x4 h.g14.c2846 (neg2 b85) b22 b56 b63
  exact u4x4 h.g16.c3139 b32 b33 b34 b67

theorem d11508 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 39 ∨ v 38 ∨ v 77 ∨ v 84 ∨ v 33 ∨ v 36 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 41 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b50 : ¬ v 50 := u12x6 (d11493 v h) (neg2 b6) b39 b38 b77 b84 b33 b36 (neg2 b47) (neg2 b43) b34 (neg2 b48)
  have b31 : ¬ v 31 := u7x0 (d11492 v h) b4 b39 (neg2 b46) (neg2 b45) b36 (neg2 b43)
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b85 : v 85 := u4x3 h.g33.c5812 b3 b31 b38
  exact u5x5 h.g30.c4952 (neg2 b64) b1 b77 b84 (neg2 b85)

theorem d11509 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 84 ∨ v 33 ∨ v 5 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b6 : ¬ v 6 := u12x0 (d11508 v h) b39 b38 b77 b84 b33 b36 (neg2 b47) (neg2 b43) b41 b34 (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b78 : ¬ v 78 := u5x0 h.g6.c727 b1 (neg2 b50) b6 b69
  have b89 : v 89 := u5x4 h.g43.c7696 (neg2 b50) b6 b34 b82
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  exact u4x4 h.g38.c7094 b5 (neg2 b75) b78 (neg2 b89)

theorem d11510 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 90 ∨ ¬ v 35 ∨ v 85 ∨ v 84 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : ¬ v 71 := u4x2 h.g29.c4912 (neg2 b62) b36 b90
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : v 39 := u4x1 h.g37.c6865 (neg2 b62) b32 b90
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d11511 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 50 ∨ ¬ v 35 ∨ v 82 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b46 : ¬ v 46 := u4x1 h.g4.c436 (neg2 b39) (neg2 b40) (neg2 b47)
  exact u5x5 h.g35.c6537 (neg2 b50) b4 b32 b82 b46

theorem d11512 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 35 ∨ ¬ v 78 ∨ v 82 ∨ ¬ v 6 ∨ ¬ v 77 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b56 : ¬ v 56 := u4x0 h.g47.c8337 b49 (neg2 b77) b82
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u5x4 h.g6.c731 (neg2 b78) b1 b5 b62
  have b69 : v 69 := u5x4 h.g6.c730 (neg2 b78) b1 b5 b62
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b39 : ¬ v 39 := u8x0 (d11511 v h) (neg2 b50) (neg2 b35) b82 (neg2 b42) (neg2 b47) (neg2 b7) (neg2 b40)
  have b88 : ¬ v 88 := u5x0 h.g22.c3905 b39 b56 b41 (neg2 b69)
  have b53 : v 53 := u4x1 h.g20.c3608 b39 b41 (neg2 b69)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b28 : v 28 := u5x1 h.g47.c8256 (neg2 b53) (neg2 b77) b82 b49
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d11513 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 6 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b55 : ¬ v 55 := u4x0 h.g44.c7838 b41 b34 (neg2 b90)
  have b69 : ¬ v 69 := u4x0 h.g45.c8027 b41 b34 (neg2 b90)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b57 : ¬ v 57 := u5x3 h.g6.c715 (neg2 b78) b1 b55 b69
  exact u4x4 h.g12.c2406 b22 b26 b57 b28

theorem d11514 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 90 ∨ ¬ v 78 ∨ v 82 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 77 ∨ v 84 ∨ ¬ v 42 ∨ v 36 ∨ ¬ v 47 ∨ v 49 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b62 : v 62 := u14x0 (d11512 v h) (neg2 b35) (neg2 b78) b82 (neg2 b6) (neg2 b77) (neg2 b42) b36 (neg2 b47) b49 b41 (neg2 b7) b34 (neg2 b40)
  exact u11x11 (d11510 v h) (neg2 b62) b90 (neg2 b35) b85 b84 (neg2 b42) b36 (neg2 b47) (neg2 b7) (neg2 b40) (neg2 b70)

theorem d11515 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 6 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b84 : ¬ v 84 := u7x0 (d11507 v h) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u9x0 (d11509 v h) b84 b33 b5 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b90 : ¬ v 90 := u9x0 (d11513 v h) (neg2 b78) (neg2 b6) (neg2 b47) (neg2 b43) b41 (neg2 b7) b34 (neg2 b48)
  have b35 : ¬ v 35 := u17x0 (d11514 v h) b90 (neg2 b78) b82 b85 (neg2 b6) (neg2 b77) b84 (neg2 b42) b36 (neg2 b47) b49 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  exact u5x5 h.g25.c4277 (neg2 b77) b49 b54 b61 (neg2 b70)

theorem d11516 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 85 ∨ ¬ v 6 ∨ v 84 ∨ v 33 ∨ v 5 ∨ ¬ v 47 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b71 : ¬ v 71 := u4x1 (d9511 v h) b1 b36 (neg2 b85)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b88 : ¬ v 88 := u4x3 h.g34.c6443 b4 b71 b39
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b57 : v 57 := u4x2 h.g12.c2405 b22 b26 (neg2 b67)
  have b74 : v 74 := u4x1 h.g27.c4553 b22 b36 (neg2 b85)
  exact u5x5 h.g5.c625 (neg2 b74) b4 b5 (neg2 b57) b68

theorem d11517 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : ¬ v 84 := u7x0 (d11507 v h) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b85 : v 85 := u8x0 (d11515 v h) (neg2 b6) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b32 : v 32 := u11x0 (d11516 v h) (neg2 b85) (neg2 b6) b84 b33 b5 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b88 : ¬ v 88 := u4x2 (d9514 v h) (neg2 b32) b36 (neg2 b85)
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d11518 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u7x0 (d11517 v h) b33 (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b64 : ¬ v 64 := u5x4 h.g7.c926 (neg2 b85) b1 b5 b6
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b75 : v 75 := u5x2 h.g27.c4580 (neg2 b50) b1 b36 (neg2 b85)
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  have b68 : v 68 := u5x4 h.g5.c646 (neg2 b75) b5 (neg2 b50) b6
  exact u4x4 h.g18.c3464 (neg2 b89) b33 b34 (neg2 b68)

theorem d11519 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 89 ∨ v 35 ∨ v 5 ∨ v 36 ∨ v 49 ∨ v 41 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  exact u4x4 h.g8.c1028 (neg2 b89) b5 b63 (neg2 b64)

theorem d11520 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d11447 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u6x0 (d11487 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b36 : ¬ v 36 := u4x0 h.g4.c424 (neg2 b43) (neg2 b40) (neg2 b47)
  have b42 : v 42 := u6x0 (d11498 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u6x0 (d11518 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b89 : v 89 := u5x1 (d10730 v h) b29 b35 b34 b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b45 : ¬ v 45 := u7x0 (d11497 v h) (neg2 b6) b85 (neg2 b33) (neg2 b47) (neg2 b40) (neg2 b48)
  have b84 : ¬ v 84 := u8x0 (d11519 v h) (neg2 b89) b35 b5 b36 b49 b41 b34
  have b77 : v 77 := u4x2 h.g34.c6411 (neg2 b70) b45 b84
  have b61 : v 61 := u8x0 (d9746 v h) b49 b35 b36 (neg2 b77) b29 (neg2 b70) b5
  have b83 : v 83 := u5x3 h.g48.c8472 (neg2 b61) b35 (neg2 b77) b49
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  exact u4x4 (d10184 v h) (neg2 b83) (neg2 b90) b34 b41

theorem d11521 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 47 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b21 : v 21 := u4x0 h.g46.c8124 (neg2 b77) (neg2 b84) b49
  have b42 : v 42 := u5x1 h.g48.c8502 (neg2 b62) (neg2 b77) (neg2 b84) b49
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  exact u13x13 (d11506 v h) (neg2 b6) b19 (neg2 b77) (neg2 b84) b33 b5 (neg2 b42) b36 b49 b41 (neg2 b7) b34 (neg2 b70)

theorem d11522 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b76 : v 76 := u5x2 h.g29.c4770 (neg2 b57) b1 b36 b43
  have b6 : ¬ v 6 := u8x0 (d11521 v h) b47 b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b50 : ¬ v 50 := u6x0 (d11408 v h) b63 (neg2 b76) b33 b41 b6
  have b42 : v 42 := u4x3 h.g19.c3528 b36 b50 b41
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  exact u5x5 h.g7.c926 (neg2 b85) b1 b5 b6 (neg2 b64)

theorem d11523 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 42 ∨ v 5 ∨ v 49 ∨ ¬ v 6 ∨ ¬ v 77 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b21 : v 21 := u4x0 h.g46.c8124 (neg2 b77) (neg2 b84) b49
  have b19 : v 19 := u13x1 (d11506 v h) (neg2 b6) (neg2 b77) (neg2 b84) b33 b5 (neg2 b42) b36 b49 b41 (neg2 b7) b34 (neg2 b70)
  exact u4x4 h.g2.c293 (neg2 b19) (neg2 b40) (neg2 b21) (neg2 b42)

theorem d11524 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 84 ∨ ¬ v 76 ∨ ¬ v 42 ∨ v 82 ∨ ¬ v 78 ∨ v 49 ∨ v 85 ∨ ¬ v 47 ∨ v 71 ∨ ¬ v 77 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b90 : v 90 := u17x1 (d11514 v h) (neg2 b35) (neg2 b78) b82 b85 (neg2 b6) (neg2 b77) b84 (neg2 b42) b36 (neg2 b47) b49 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g43.c7811 b34 b41 (neg2 b90)
  exact u4x4 h.g21.c3769 (neg2 b76) b41 b54 b68

theorem d11525 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 76 ∨ ¬ v 70 ∨ ¬ v 42 ∨ v 82 ∨ ¬ v 78 ∨ v 49 ∨ v 85 ∨ ¬ v 47 ∨ v 71 ∨ ¬ v 77 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b35 : ¬ v 35 := u18x0 (d11524 v h) b84 (neg2 b76) (neg2 b42) b82 (neg2 b78) b49 b85 (neg2 b47) b71 (neg2 b77) b36 b33 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g17.c3303 b34 b33 b35
  exact u7x7 (d9497 v h) b33 b41 b83 b84 b34 b35 (neg2 b76)

theorem d11526 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u7x0 (d11522 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b49 : ¬ v 49 := u8x0 (d11333 v h) b33 (neg2 b47) b43 b85 b41 (neg2 b7) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b62 : v 62 := u7x0 (d10637 v h) b41 (neg2 b78) b49 b43 b36 b5
  have b42 : v 42 := u4x1 h.g48.c8505 (neg2 b62) (neg2 b77) b49
  have b76 : v 76 := u5x2 h.g29.c4902 (neg2 b62) b36 (neg2 b78) b43
  have b84 : ¬ v 84 := u13x0 (d11523 v h) (neg2 b42) b5 b49 (neg2 b6) (neg2 b77) b36 b33 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  exact u17x17 (d11525 v h) b84 (neg2 b76) (neg2 b70) (neg2 b42) b82 (neg2 b78) b49 b85 (neg2 b47) b71 (neg2 b77) b36 b33 b41 (neg2 b7) b34 (neg2 b40)

theorem d11527 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 85 ∨ ¬ v 47 ∨ v 36 ∨ v 33 ∨ v 43 ∨ v 41 ∨ ¬ v 7 ∨ v 34 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b68 : v 68 := u5x4 h.g5.c646 (neg2 b75) b5 (neg2 b50) b6
  exact u4x4 h.g18.c3464 (neg2 b89) b33 b34 (neg2 b68)

theorem d11530 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 49 ∨ v 5 ∨ ¬ v 85 ∨ v 36 ∨ v 43 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  exact u5x5 h.g7.c920 (neg2 b85) b1 b5 b63 (neg2 b64)

theorem d11531 (v : Nat → Prop) (h : Inputs v) : v 88 ∨ ¬ v 6 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : ¬ v 88 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b47 : v 47 := u7x0 (d11522 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u7x0 (d11526 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u10x0 (d11527 v h) (neg2 b85) (neg2 b47) b36 b33 b43 b41 (neg2 b7) b34 (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b84 : ¬ v 84 := u13x0 (d11523 v h) (neg2 b42) b5 b49 (neg2 b6) (neg2 b77) b36 b33 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b50 : v 50 := u7x0 (d11530 v h) b49 b5 (neg2 b85) b36 b43 b41
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b61 : v 61 := u4x3 h.g13.c2649 (neg2 b77) b28 b26
  have b82 : ¬ v 82 := u4x2 h.g39.c7186 b26 b33 b88
  have b35 : v 35 := u5x0 (d9186 v h) (neg2 b75) b33 (neg2 b61) b34
  have b56 : ¬ v 56 := u4x0 h.g47.c8337 b49 (neg2 b77) b82
  have b39 : ¬ v 39 := u8x0 (d11511 v h) (neg2 b50) (neg2 b35) b82 (neg2 b42) (neg2 b47) (neg2 b7) (neg2 b40)
  have b53 : ¬ v 53 := u5x0 h.g47.c8256 b28 (neg2 b77) b82 b49
  have b69 : ¬ v 69 := u5x4 h.g21.c3824 (neg2 b85) b36 b56 b41
  have b67 : v 67 := u4x3 h.g20.c3607 b39 b53 b41
  have b83 : ¬ v 83 := u5x0 h.g17.c3298 b34 b33 (neg2 b61) b69
  have b91 : v 91 := u5x4 h.g41.c7480 (neg2 b67) b26 b33 b84
  have b63 : ¬ v 63 := u4x0 h.g49.c8526 b49 (neg2 b77) b83
  exact u4x4 h.g15.c3009 (neg2 b91) b28 b56 b63

theorem d11532 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u7x0 (d11522 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u7x0 (d11526 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u10x0 (d11527 v h) (neg2 b85) (neg2 b47) b36 b33 b43 b41 (neg2 b7) b34 (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : ¬ v 71 := u4x2 h.g31.c5130 (neg2 b70) b43 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b84 : ¬ v 84 := u13x0 (d11523 v h) (neg2 b42) b5 b49 (neg2 b6) (neg2 b77) b36 b33 b41 (neg2 b7) b34 (neg2 b40) (neg2 b70)
  have b88 : v 88 := u8x0 (d11531 v h) (neg2 b6) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 (d9370 v h) b36 (neg2 b88) (neg2 b85)
  have b32 : ¬ v 32 := u4x0 (d9514 v h) b36 (neg2 b88) (neg2 b85)
  have b39 : v 39 := u4x2 h.g34.c6443 b4 b71 (neg2 b88)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d11533 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 33 ∨ v 41 ∨ ¬ v 7 ∨ ¬ v 40 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u7x0 (d11522 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u7x0 (d11526 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b42 : v 42 := u10x0 (d11527 v h) (neg2 b85) (neg2 b47) b36 b33 b43 b41 (neg2 b7) b34 (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b50 : v 50 := u7x0 (d11530 v h) b49 b5 (neg2 b85) b36 b43 b41
  have b75 : v 75 := u5x2 h.g27.c4581 (neg2 b50) b1 b36 b43
  have b6 : ¬ v 6 := u7x0 (d11532 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b68 : v 68 := u5x4 h.g5.c646 (neg2 b75) b5 (neg2 b50) b6
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  exact u4x4 h.g18.c3464 (neg2 b89) b33 b34 (neg2 b68)

theorem d11534 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 85 ∨ ¬ v 50 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4595 (neg2 b50) b1 b29 (neg2 b78) (neg2 b85)

theorem d11535 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 78 ∨ v 29 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4784 (neg2 b57) b1 b29 (neg2 b78) (neg2 b85)

theorem d11537 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 78 ∨ v 29 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4594 (neg2 b50) b1 b29 (neg2 b78) b89

theorem d11540 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 50 ∨ v 82 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4593 (neg2 b50) b1 b29 b82 b43

theorem d11541 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 78 ∨ v 43 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g27.c4596 (neg2 b50) b1 b29 (neg2 b78) b43

theorem d11543 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 57 ∨ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4782 (neg2 b57) b1 b29 b83 b43

theorem d11544 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 78 ∨ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g29.c4785 (neg2 b57) b1 b29 (neg2 b78) b43

theorem d11546 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 78 ∨ v 43 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4974 (neg2 b64) b1 b29 (neg2 b78) b43

theorem d11548 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 84 ∨ v 29 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g30.c4971 (neg2 b64) b1 b29 b84 b43

theorem d11549 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 63 ∨ ¬ v 85 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c903 (neg2 b85) b1 b56 b63 b7

theorem d11550 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 63 ∨ v 7 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c921 (neg2 b85) b1 b5 b63 b7

theorem d11551 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 63 ∨ v 7 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c912 (neg2 b85) b1 (neg2 b50) b63 b7

theorem d11552 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 50 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c910 (neg2 b85) b1 (neg2 b50) b63 b70

theorem d11553 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 63 ∨ v 5 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c920 (neg2 b85) b1 b5 b63 (neg2 b64)

theorem d11554 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 5 ∨ v 70 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c919 (neg2 b85) b1 b5 b63 b70

theorem d11555 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 63 ∨ ¬ v 85 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c911 (neg2 b85) b1 (neg2 b50) b63 (neg2 b64)

theorem d11556 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 56 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c901 (neg2 b85) b1 b56 b63 b70

theorem d11558 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 56 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c909 (neg2 b85) b1 b56 b6 b7

theorem d11560 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 56 ∨ ¬ v 85 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c908 (neg2 b85) b1 b56 b6 (neg2 b64)

theorem d11561 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 63 ∨ ¬ v 85 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c902 (neg2 b85) b1 b56 b63 (neg2 b64)

theorem d11563 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 85 ∨ v 56 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c906 (neg2 b85) b1 b56 (neg2 b57) b7

theorem d11564 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 56 ∨ ¬ v 85 ∨ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c904 (neg2 b85) b1 b56 (neg2 b57) b70

theorem d11565 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ v 56 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c905 (neg2 b85) b1 b56 (neg2 b57) (neg2 b64)

theorem d11566 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 6 ∨ v 70 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c907 (neg2 b85) b1 b56 b6 b70

theorem d11569 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 62 ∨ ¬ v 78 ∨ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c713 (neg2 b78) b1 b55 b62 (neg2 b64)

theorem d11570 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 55 ∨ v 69 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c712 (neg2 b78) b1 b55 b62 b69

theorem d11571 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 78 ∨ v 7 ∨ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c714 (neg2 b78) b1 b55 b62 b7

theorem d11572 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 69 ∨ ¬ v 78 ∨ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c715 (neg2 b78) b1 b55 (neg2 b57) b69

theorem d11574 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 78 ∨ v 69 ∨ ¬ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c721 (neg2 b78) b1 (neg2 b50) b62 b69

theorem d11575 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 78 ∨ v 6 ∨ v 55 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c718 (neg2 b78) b1 b55 b6 b69

theorem d11576 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 78 ∨ v 69 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g6.c730 (neg2 b78) b1 b5 b62 b69

theorem d11577 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 57 ∨ v 7 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c915 (neg2 b85) b1 (neg2 b50) (neg2 b57) b7

theorem d11578 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c918 (neg2 b85) b1 (neg2 b50) b6 b7

theorem d11579 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 85 ∨ v 7 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d10377 v h) 
  exact u5x5 h.g7.c927 (neg2 b85) b1 b5 b6 b7

end Cached8101.SevenCore
