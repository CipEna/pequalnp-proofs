import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup14

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12990 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 86 ∨ v 72 ∨ ¬ v 13 ∨ v 77 ∨ ¬ v 48 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b10 : v 10 := u4x0 h.g33.c5821 b72 b38 b86
  exact u4x4 h.g1.c224 (neg2 b10) (neg2 b45) (neg2 b13) (neg2 b48)

theorem d12991 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 69 ∨ v 58 ∨ ¬ v 13 ∨ v 78 ∨ v 57 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 40 ∨ v 77 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 35 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b65 : ¬ v 65 := u4x3 h.g8.c1091 b8 b50 b57
  have b14 : v 14 := u4x3 h.g8.c1092 b8 b50 b57
  have b44 : v 44 := u4x0 h.g23.c4051 b47 b58 b65
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b2 : ¬ v 2 := u4x0 h.g1.c115 (neg2 b44) (neg2 b6) (neg2 b48)
  have b72 : ¬ v 72 := u4x1 h.g31.c5155 b2 b37 b85
  have b86 : ¬ v 86 := u4x3 h.g32.c5741 (neg2 b69) b37 b77
  have b11 : ¬ v 11 := u4x0 h.g1.c186 (neg2 b32) (neg2 b14) (neg2 b35)
  have b39 : v 39 := u4x2 h.g35.c6469 b11 b72 b86
  have b38 : v 38 := u7x0 (d12990 v h) b86 b72 (neg2 b13) b77 (neg2 b48) (neg2 b70)
  have b3 : ¬ v 3 := u4x0 h.g0.c97 (neg2 b38) (neg2 b5) (neg2 b40)
  have b31 : ¬ v 31 := u4x0 h.g3.c390 (neg2 b38) (neg2 b32) (neg2 b39)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d12992 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 42 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b84 : v 84 := u7x0 (d12979 v h) b42 (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b40 : v 40 := u5x3 (d10337 v h) b41 b49 (neg2 b84) b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b55 : ¬ v 55 := u4x2 h.g21.c3780 (neg2 b76) b41 b42
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b6 : v 6 := u4x3 h.g7.c882 (neg2 b84) b7 b55
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b85 : ¬ v 85 := u4x3 h.g28.c4700 (neg2 b54) b29 b82
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b5 : v 5 := u8x7 (d10268 v h) (neg2 b62) b34 (neg2 b84) b49 b41 b29 b42
  have b63 : ¬ v 63 := u5x3 h.g26.c4487 (neg2 b84) b49 b47 (neg2 b70)
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b13 : v 13 := u16x0 (d12989 v h) b78 (neg2 b6) b85 b68 (neg2 b76) (neg2 b5) (neg2 b40) b77 (neg2 b71) (neg2 b84) b42 (neg2 b48) (neg2 b70) (neg2 b35) (neg2 b43)
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b58 : ¬ v 58 := u5x3 h.g9.c1192 (neg2 b71) b8 b12 b68
  have b61 : v 61 := u5x3 h.g9.c1189 (neg2 b71) b8 b12 b68
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b69 : v 69 := u5x4 h.g17.c3280 (neg2 b83) b34 b55 (neg2 b61)
  have b91 : v 91 := u4x3 h.g45.c8008 (neg2 b69) b41 b77
  have b50 : v 50 := u15x0 (d12991 v h) (neg2 b69) b58 (neg2 b13) b78 b57 (neg2 b6) b85 (neg2 b5) (neg2 b40) b77 (neg2 b48) (neg2 b70) (neg2 b35) (neg2 b43)
  exact u4x4 h.g8.c1074 (neg2 b91) b7 (neg2 b50) b63

theorem d12993 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b84 : v 84 := u7x0 (d12979 v h) b42 (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b40 : v 40 := u5x3 (d10337 v h) b41 b49 (neg2 b84) b42
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b90 : ¬ v 90 := u5x0 (d12844 v h) (neg2 b76) b41 (neg2 b40) b42
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b78 : v 78 := u7x0 (d12992 v h) b42 (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b61 : ¬ v 61 := u4x0 h.g29.c4891 b29 (neg2 b78) b90
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  exact u5x5 h.g47.c8333 (neg2 b56) b49 b75 b42 (neg2 b91)

theorem d12994 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 63 ∨ v 47 ∨ v 33 ∨ v 77 ∨ v 49 ∨ v 41 ∨ ¬ v 70 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  have b69 : v 69 := u5x4 h.g16.c3166 (neg2 b78) b29 b33 b34
  have b56 : v 56 := u4x2 h.g8.c1065 (neg2 b91) b7 b63
  have b75 : v 75 := u5x2 h.g47.c8327 (neg2 b56) b49 b82 (neg2 b91)
  have b90 : ¬ v 90 := u4x3 h.g45.c8009 (neg2 b69) b41 b77
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  exact u4x4 h.g29.c4891 (neg2 b61) b29 (neg2 b78) b90

theorem d12995 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 28 ∨ v 57 ∨ v 50 ∨ ¬ v 48 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b14 : ¬ v 14 := u4x2 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b28)
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d12996 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 50 ∨ ¬ v 69 ∨ v 78 ∨ ¬ v 5 ∨ v 82 ∨ v 68 ∨ ¬ v 40 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : v 54 := u5x2 h.g21.c3767 (neg2 b76) b41 (neg2 b62) (neg2 b69)
  have b55 : ¬ v 55 := u5x2 h.g21.c3775 (neg2 b76) b41 (neg2 b62) b68
  have b85 : ¬ v 85 := u4x3 h.g28.c4700 (neg2 b54) b29 b82
  have b6 : v 6 := u4x3 h.g7.c882 (neg2 b84) b7 b55
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b4 : ¬ v 4 := u6x0 (d10680 v h) (neg2 b69) b77 (neg2 b6) (neg2 b5) (neg2 b48)
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b28 : v 28 := u4x0 h.g46.c8142 b74 (neg2 b84) b49
  have b88 : ¬ v 88 := u4x3 h.g38.c7037 (neg2 b69) b39 b77
  have b27 : v 27 := u4x0 h.g43.c7666 (neg2 b76) b41 b88
  have b13 : ¬ v 13 := u7x0 (d12995 v h) (neg2 b27) (neg2 b28) b57 b50 (neg2 b48) (neg2 b43)
  have b14 : v 14 := u4x1 h.g9.c1530 (neg2 b84) b55 b13
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  exact u4x4 h.g1.c209 (neg2 b12) (neg2 b40) (neg2 b14) (neg2 b42)

theorem d12997 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 40 ∨ ¬ v 84 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b42 : v 42 := u6x0 (d12993 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b63 : ¬ v 63 := u5x3 h.g26.c4487 (neg2 b84) b49 b47 (neg2 b70)
  have b78 : ¬ v 78 := u10x0 (d12994 v h) b63 b47 b33 b77 b49 b41 (neg2 b70) b34 b7
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b5 : v 5 := u11x1 (d11460 v h) b33 (neg2 b42) b29 b47 b49 (neg2 b43) b41 b34 (neg2 b40) (neg2 b70)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b69 : v 69 := u4x3 h.g17.c3301 (neg2 b83) b34 b33
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b91 : v 91 := u4x3 h.g45.c8008 (neg2 b69) b41 b77
  have b50 : ¬ v 50 := u4x2 h.g8.c1074 (neg2 b91) b7 b63
  have b76 : ¬ v 76 := u15x0 (d12996 v h) b50 (neg2 b69) b78 (neg2 b5) b82 b68 (neg2 b40) (neg2 b84) (neg2 b42) b49 (neg2 b48) (neg2 b35) (neg2 b43) b7
  have b45 : v 45 := u9x0 (d11422 v h) b76 (neg2 b42) b77 b47 b33 b49 (neg2 b40) (neg2 b70)
  have b38 : v 38 := u4x1 h.g34.c6199 (neg2 b62) b76 b90
  exact u4x4 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38) (neg2 b45)

theorem d12999 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 75 ∨ ¬ v 54 ∨ v 82 ∨ ¬ v 42 ∨ ¬ v 35 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b31 : ¬ v 31 := u4x0 h.g3.c393 (neg2 b38) (neg2 b35) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  exact u5x5 h.g33.c5979 (neg2 b54) b31 b75 b82 b45

theorem d13000 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 84 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b42 : v 42 := u6x0 (d12993 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b63 : ¬ v 63 := u5x3 h.g26.c4487 (neg2 b84) b49 b47 (neg2 b70)
  have b83 : ¬ v 83 := u8x0 (d12997 v h) (neg2 b40) (neg2 b84) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b85 : ¬ v 85 := u4x3 h.g28.c4700 (neg2 b54) b29 b82
  have b56 : ¬ v 56 := u4x0 h.g47.c8331 b49 b75 (neg2 b84)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b38 : ¬ v 38 := u7x0 (d12999 v h) b75 (neg2 b54) b82 (neg2 b42) (neg2 b35) (neg2 b43)
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b3 : v 3 := u5x1 h.g34.c6253 (neg2 b64) b77 b38 b91
  exact u4x4 h.g1.c119 (neg2 b3) (neg2 b45) (neg2 b6) (neg2 b48)

theorem d13002 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 47 ∨ v 40 ∨ ¬ v 84 ∨ v 49 ∨ v 41 ∨ ¬ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u5x0 h.g46.c8169 b7 b75 (neg2 b84) b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8331 b49 b75 (neg2 b84)
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b6 : v 6 := u5x1 h.g44.c7891 (neg2 b64) b34 b41 b91
  have b5 : v 5 := u5x1 h.g40.c7387 (neg2 b64) b77 b40 b91
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d13003 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b40 : ¬ v 40 := u7x0 (d13000 v h) (neg2 b84) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b75 : v 75 := u9x0 (d13002 v h) (neg2 b47) b40 (neg2 b84) b49 b41 (neg2 b48) b34 b7
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  exact u4x4 h.g40.c7342 (neg2 b62) b40 (neg2 b75) b90

theorem d13004 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b84 : ¬ v 84 := u6x0 (d13003 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b47 : v 47 := u4x1 h.g42.c7554 (neg2 b70) (neg2 b75) b84
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b85 : ¬ v 85 := u4x3 h.g31.c5078 (neg2 b68) b29 b84
  have b6 : v 6 := u4x3 h.g8.c1080 (neg2 b91) b7 (neg2 b50)
  have b5 : v 5 := u4x0 h.g38.c7099 (neg2 b75) b40 b85
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d13005 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b75 : ¬ v 75 := u6x0 (d13004 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b84 : ¬ v 84 := u6x0 (d13003 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b33 : v 33 := u4x1 h.g15.c3059 b29 b34 (neg2 b68)
  have b54 : ¬ v 54 := u4x1 h.g15.c3050 b29 b34 (neg2 b68)
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b85 : ¬ v 85 := u4x3 h.g31.c5078 (neg2 b68) b29 b84
  have b82 : v 82 := u5x3 h.g46.c8166 (neg2 b50) b7 b75 b49
  have b6 : v 6 := u4x3 h.g8.c1080 (neg2 b91) b7 (neg2 b50)
  have b63 : v 63 := u4x3 h.g8.c1074 (neg2 b91) b7 (neg2 b50)
  have b5 : ¬ v 5 := u8x6 (d10699 v h) (neg2 b6) (neg2 b63) (neg2 b36) b85 (neg2 b43) b49 (neg2 b48)
  have b47 : v 47 := u4x1 h.g26.c4433 (neg2 b82) (neg2 b63) (neg2 b70)
  have b77 : ¬ v 77 := u4x0 h.g25.c4281 b49 b54 (neg2 b63)
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  exact u4x4 h.g37.c6865 (neg2 b62) b39 b32 b90

theorem d13006 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 82 ∨ ¬ v 50 ∨ ¬ v 47 ∨ v 76 ∨ v 40 ∨ v 49 ∨ v 41 ∨ ¬ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u4x3 h.g8.c1074 (neg2 b91) b7 (neg2 b50)
  have b6 : v 6 := u4x3 h.g8.c1080 (neg2 b91) b7 (neg2 b50)
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  exact u4x4 h.g40.c7333 (neg2 b62) b40 b76 b90

theorem d13007 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 64 ∨ v 69 ∨ ¬ v 82 ∨ ¬ v 47 ∨ v 76 ∨ v 40 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b12 : ¬ v 12 := u4x0 h.g2.c229 (neg2 b47) (neg2 b13) (neg2 b48)
  exact u4x4 h.g8.c1108 b8 b12 b57 b64

theorem d13008 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 47 ∨ v 76 ∨ v 40 ∨ v 75 ∨ v 84 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b82 : v 82 := u5x3 h.g46.c8166 (neg2 b50) b7 b75 b49
  have b91 : ¬ v 91 := u11x0 (d13006 v h) (neg2 b82) (neg2 b50) (neg2 b47) b76 b40 b49 b41 (neg2 b48) b34 b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b5 : v 5 := u11x0 (d13007 v h) b64 b69 (neg2 b82) (neg2 b47) b76 b40 (neg2 b48) (neg2 b43) b34 b7
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  exact u4x4 (d11578 v h) (neg2 b50) (neg2 b85) b6 b7

theorem d13009 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 76 ∨ v 40 ∨ v 75 ∨ v 84 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u11x0 (d13008 v h) (neg2 b47) b76 b40 b75 b84 b49 (neg2 b48) (neg2 b43) b34 b7
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b91 : v 91 := u4x0 (d11710 v h) (neg2 b64) b29 b84
  have b85 : ¬ v 85 := u4x0 (d11712 v h) b29 b84 (neg2 b64)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b61 : v 61 := u4x1 (d11614 v h) (neg2 b71) b5 b7
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b78 : ¬ v 78 := u5x3 h.g29.c4873 (neg2 b61) b29 b76 b90
  have b89 : v 89 := u14x3 (d10409 v h) b34 (neg2 b83) b90 b40 b75 b7 b84 b41 (neg2 b43) b49 (neg2 b36) b29 b5
  have b77 : ¬ v 77 := u4x1 h.g45.c8066 b7 b78 (neg2 b91)
  exact u5x5 h.g40.c7388 (neg2 b64) b5 b77 b40 (neg2 b89)

theorem d13010 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b68 : ¬ v 68 := u6x0 (d13005 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b75 : ¬ v 75 := u6x0 (d13004 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b84 : ¬ v 84 := u6x0 (d13003 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u6x0 (d12987 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b47 : ¬ v 47 := u10x0 (d13009 v h) b76 b40 b75 b84 b49 (neg2 b48) (neg2 b43) b34 b7
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b61 : v 61 := u4x3 h.g25.c4296 (neg2 b77) b49 b47
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  exact u5x5 h.g44.c7832 (neg2 b55) b41 b34 b82 (neg2 b90)

theorem d13011 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b42 : v 42 := u6x0 (d12993 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b84 : ¬ v 84 := u6x0 (d13003 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b40 : v 40 := u6x0 (d13010 v h) (neg2 b48) (neg2 b70) (neg2 b43) b34 b7
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  exact u4x4 h.g42.c7563 (neg2 b70) b47 b33 b84

theorem d13012 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 83 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b56 : ¬ v 56 := u4x1 (d12586 v h) (neg2 b70) b47 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g3.c414 (neg2 b45) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b4 : v 4 := u4x0 h.g35.c6460 b32 b39 b85
  have b3 : v 3 := u4x0 h.g33.c5812 b31 b38 b85
  exact u4x4 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4) (neg2 b46)

theorem d13013 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 61 ∨ v 78 ∨ ¬ v 5 ∨ v 85 ∨ v 76 ∨ ¬ v 47 ∨ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b46 : v 46 := u5x4 h.g36.c6816 (neg2 b61) b32 b76 b83
  have b4 : v 4 := u4x0 h.g35.c6454 b32 b78 b85
  exact u4x4 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5) (neg2 b47)

theorem d13014 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 85 ∨ v 76 ∨ v 42 ∨ ¬ v 49 ∨ v 40 ∨ ¬ v 47 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 35 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b78 : ¬ v 78 := u4x2 (d11711 v h) (neg2 b64) b91 b29
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b61 : v 61 := u4x0 (d11613 v h) (neg2 b71) b7 b54
  have b32 : v 32 := u8x0 (d13013 v h) (neg2 b61) b78 (neg2 b5) b85 b76 (neg2 b47) b83
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b74 : ¬ v 74 := u5x0 h.g24.c4202 b46 b54 b48 (neg2 b70)
  have b53 : v 53 := u4x1 h.g23.c4094 b46 b48 (neg2 b70)
  have b81 : ¬ v 81 := u4x3 h.g38.c7062 (neg2 b70) b46 b77
  have b27 : v 27 := u4x0 h.g42.c7653 b74 b81 b48
  have b22 : v 22 := u5x1 h.g28.c4672 (neg2 b53) b29 b82 b89
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d13015 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 76 ∨ ¬ v 49 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b63 : v 63 := u12x0 (d13014 v h) b85 b76 b42 (neg2 b49) b40 (neg2 b47) b48 (neg2 b70) (neg2 b35) b34 b7
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d13016 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 61 ∨ ¬ v 64 ∨ v 42 ∨ ¬ v 47 ∨ ¬ v 84 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b62 : ¬ v 62 := u4x2 h.g20.c3624 b39 b40 b42
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b91 : ¬ v 91 := u4x3 h.g47.c8306 (neg2 b55) b42 b75
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  exact u5x5 h.g37.c6901 (neg2 b64) b4 b77 b39 b91

theorem d13017 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 49 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b85 : v 85 := u7x0 (d13015 v h) b76 (neg2 b49) (neg2 b70) (neg2 b43) b34 b7
  have b61 : ¬ v 61 := u4x0 h.g29.c4889 b29 b83 (neg2 b85)
  have b46 : ¬ v 46 := u8x0 (d13016 v h) b61 (neg2 b64) b42 (neg2 b47) (neg2 b84) (neg2 b43) b7
  have b56 : ¬ v 56 := u4x1 h.g23.c4103 b46 b48 (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g37.c6870 b46 b76 b83
  exact u4x4 (d11549 v h) b56 b63 (neg2 b85) b7

theorem d13018 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 77 ∨ v 89 ∨ ¬ v 54 ∨ ¬ v 49 ∨ ¬ v 70 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b31 : v 31 := u4x1 h.g33.c6001 (neg2 b54) b38 b89
  exact u4x4 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35) (neg2 b49)

theorem d13019 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b76 : v 76 := u6x0 (d13017 v h) (neg2 b49) (neg2 b70) (neg2 b43) b34 b7
  have b56 : ¬ v 56 := u4x2 h.g25.c4265 (neg2 b76) b48 (neg2 b70)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b69 : v 69 := u4x3 h.g17.c3274 (neg2 b82) b33 b34
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b89 : ¬ v 89 := u4x3 h.g41.c7541 (neg2 b69) b40 b33
  have b77 : ¬ v 77 := u4x1 h.g46.c8072 b7 b42 (neg2 b91)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b6 : v 6 := u5x3 h.g8.c1070 (neg2 b91) b7 b56 (neg2 b64)
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b75 : v 75 := u4x2 h.g47.c8306 (neg2 b55) b42 (neg2 b91)
  have b61 : v 61 := u5x3 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b68
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b32 : v 32 := u7x0 (d12775 v h) b78 b85 (neg2 b6) b89 (neg2 b41) (neg2 b55)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b38 : v 38 := u7x0 (d13018 v h) b77 b89 (neg2 b54) (neg2 b49) (neg2 b70) (neg2 b35)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b31 : ¬ v 31 := u4x0 h.g3.c390 (neg2 b38) (neg2 b32) (neg2 b39)
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d13020 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 20 ∨ v 57 ∨ v 50 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b14 : ¬ v 14 := u4x2 h.g1.c147 (neg2 b13) (neg2 b20) (neg2 b21)
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d13021 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 32 ∨ v 57 ∨ v 78 ∨ ¬ v 82 ∨ ¬ v 76 ∨ v 68 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 50 ∨ v 62 ∨ ¬ v 75 ∨ ¬ v 71 ∨ v 77 ∨ ¬ v 47 ∨ ¬ v 84 ∨ ¬ v 41 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b52 : v 52 := u4x1 h.g23.c4067 b45 b48 (neg2 b70)
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  have b20 : v 20 := u4x1 h.g11.c1969 (neg2 b76) (neg2 b52) b68
  have b21 : v 21 := u4x1 h.g11.c2181 (neg2 b84) (neg2 b52) b62
  have b39 : ¬ v 39 := u4x3 h.g3.c390 (neg2 b31) (neg2 b38) (neg2 b32)
  have b26 : v 26 := u7x0 (d12484 v h) (neg2 b20) (neg2 b21) (neg2 b82) (neg2 b75) b68 b62
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b53 : ¬ v 53 := u5x2 h.g12.c2482 (neg2 b71) b22 b27 b68
  have b67 : ¬ v 67 := u4x3 h.g12.c2387 b22 b50 b57
  have b13 : ¬ v 13 := u6x0 (d13020 v h) (neg2 b21) (neg2 b20) b57 b50 (neg2 b41)
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b11 : v 11 := u4x0 h.g8.c1150 b53 b13 b67
  exact u4x4 h.g2.c226 (neg2 b11) (neg2 b46) (neg2 b12) (neg2 b47)

theorem d13022 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 66 ∨ v 52 ∨ ¬ v 45 ∨ ¬ v 76 ∨ v 68 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b52 : ¬ v 52 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b10 : v 10 := u4x0 h.g8.c1123 b52 b13 b66
  exact u4x4 h.g1.c223 (neg2 b10) (neg2 b45) (neg2 b12) (neg2 b47)

theorem d13023 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 82 ∨ ¬ v 76 ∨ v 68 ∨ v 85 ∨ ¬ v 90 ∨ ¬ v 75 ∨ v 42 ∨ ¬ v 55 ∨ ¬ v 71 ∨ v 77 ∨ v 56 ∨ ¬ v 47 ∨ ¬ v 84 ∨ ¬ v 41 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b62 : ¬ v 62 := u4x2 h.g21.c3759 (neg2 b75) b40 b42
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b32 : v 32 := u7x0 (d12775 v h) b78 b85 (neg2 b6) b89 (neg2 b41) (neg2 b55)
  have b38 : ¬ v 38 := u20x0 (d13021 v h) (neg2 b32) b57 b78 (neg2 b82) (neg2 b76) b68 (neg2 b6) (neg2 b5) b50 b62 (neg2 b75) (neg2 b71) b77 (neg2 b47) (neg2 b84) (neg2 b41) b48 (neg2 b70) (neg2 b43)
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b31 : v 31 := u4x1 h.g33.c6001 (neg2 b54) b38 b89
  have b87 : ¬ v 87 := u4x3 h.g34.c6389 (neg2 b69) b38 b77
  have b59 : v 59 := u4x2 h.g19.c3594 b38 b40 b42
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32)
  have b19 : v 19 := u4x0 h.g39.c7162 b33 b40 b87
  have b53 : v 53 := u4x1 h.g23.c4094 b46 b48 (neg2 b70)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b27 : v 27 := u4x1 h.g13.c2617 (neg2 b76) (neg2 b53) b68
  have b28 : v 28 := u4x1 h.g14.c2829 (neg2 b84) (neg2 b53) b62
  have b52 : ¬ v 52 := u5x2 h.g11.c1966 (neg2 b76) b20 (neg2 b59) b68
  have b66 : ¬ v 66 := u4x3 h.g12.c2339 (neg2 b90) b20 b56
  have b13 : v 13 := u7x0 (d13022 v h) b66 b52 (neg2 b45) (neg2 b76) b68 (neg2 b47)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b14 : ¬ v 14 := u4x2 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b28)
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d13024 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 82 ∨ ¬ v 54 ∨ v 68 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 85 ∨ v 62 ∨ ¬ v 75 ∨ ¬ v 55 ∨ ¬ v 71 ∨ v 77 ∨ v 40 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 70 ∨ v 34 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b58 : ¬ v 58 := u5x3 h.g9.c1192 (neg2 b71) b8 b12 b68
  have b89 : ¬ v 89 := u4x3 h.g38.c7127 b12 (neg2 b75) b40
  have b69 : v 69 := u4x3 h.g9.c1486 (neg2 b82) b12 b62
  have b65 : ¬ v 65 := u4x3 h.g9.c1487 (neg2 b82) b12 b62
  have b37 : v 37 := u4x0 h.g19.c3557 (neg2 b55) b58 (neg2 b69)
  have b78 : ¬ v 78 := u4x2 h.g28.c4702 (neg2 b54) b29 b89
  have b30 : v 30 := u4x0 h.g15.c3076 (neg2 b54) b34 b65
  have b32 : v 32 := u7x0 (d12775 v h) b78 b85 (neg2 b6) b89 (neg2 b41) (neg2 b55)
  have b39 : ¬ v 39 := u4x3 h.g3.c386 (neg2 b30) (neg2 b37) (neg2 b32)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u4x4 h.g38.c7065 (neg2 b70) b46 b77 b39

theorem d13025 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 42 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b49 : ¬ v 49 := u5x0 (d13019 v h) (neg2 b70) (neg2 b43) b34 b7
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b68 : ¬ v 68 := u5x4 h.g18.c3470 (neg2 b90) b34 b56 (neg2 b61)
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b62 : ¬ v 62 := u4x2 h.g21.c3759 (neg2 b75) b40 b42
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b82 : v 82 := u5x3 h.g43.c7796 (neg2 b54) b34 (neg2 b76) (neg2 b90)
  have b33 : v 33 := u19x0 (d13023 v h) (neg2 b82) (neg2 b76) b68 b85 (neg2 b90) (neg2 b75) b42 (neg2 b55) (neg2 b71) b77 b56 (neg2 b47) (neg2 b84) (neg2 b41) b48 (neg2 b70) (neg2 b43) b7
  have b13 : ¬ v 13 := u19x0 (d13024 v h) (neg2 b33) (neg2 b82) (neg2 b54) b68 (neg2 b6) (neg2 b5) b85 b62 (neg2 b75) (neg2 b55) (neg2 b71) b77 b40 (neg2 b47) (neg2 b41) (neg2 b70) b34 b29
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b14 : v 14 := u4x3 h.g10.c1692 (neg2 b90) b13 b56
  exact u4x4 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b14) (neg2 b35)

theorem d13026 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 91 ∨ ¬ v 64 ∨ ¬ v 5 ∨ v 77 ∨ ¬ v 47 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : v 44 := u5x1 h.g32.c5764 (neg2 b70) b77 (neg2 b79) b91
  have b2 : v 2 := u5x1 h.g32.c5602 (neg2 b64) b77 (neg2 b79) b91
  exact u4x4 h.g1.c114 (neg2 b2) (neg2 b44) (neg2 b5) (neg2 b47)

theorem d13027 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b49 : ¬ v 49 := u5x0 (d13019 v h) (neg2 b70) (neg2 b43) b34 b7
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b62 : ¬ v 62 := u4x2 h.g21.c3759 (neg2 b75) b40 b42
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b68 : ¬ v 68 := u5x4 h.g18.c3470 (neg2 b90) b34 b56 (neg2 b61)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b76 : ¬ v 76 := u6x0 (d13025 v h) b42 (neg2 b70) (neg2 b43) b34 b7
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b79 : ¬ v 79 := u7x0 (d13026 v h) b91 (neg2 b64) (neg2 b5) b77 (neg2 b47) (neg2 b70)
  have b13 : v 13 := u4x0 h.g42.c7617 b34 b79 b48
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b58 : ¬ v 58 := u5x3 h.g9.c1192 (neg2 b71) b8 b12 b68
  have b86 : v 86 := u4x3 h.g27.c4510 b8 b29 b79
  have b37 : v 37 := u4x0 h.g19.c3558 (neg2 b55) b58 b42
  have b2 : v 2 := u5x1 h.g7.c930 (neg2 b86) b56 b63 b7
  exact u4x4 h.g0.c94 (neg2 b2) (neg2 b37) (neg2 b6) (neg2 b41)

theorem d13028 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 8 ∨ v 14 ∨ v 49 ∨ ¬ v 47 ∨ ¬ v 84 ∨ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b51 : ¬ v 51 := u4x2 h.g9.c1533 (neg2 b84) b14 b62
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b58 : ¬ v 58 := u4x2 h.g8.c1095 b8 b50 b14
  have b44 : v 44 := u4x0 h.g23.c4041 b51 b48 b49
  have b2 : v 2 := u4x0 h.g4.c443 b51 b58 (neg2 b64)
  exact u4x4 h.g1.c114 (neg2 b2) (neg2 b44) (neg2 b5) (neg2 b47)

theorem d13029 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 62 ∨ v 14 ∨ v 49 ∨ v 40 ∨ ¬ v 84 ∨ v 48 ∨ ¬ v 70 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b72 : v 72 := u4x1 h.g46.c8088 b14 (neg2 b84) b49
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b37 : v 37 := u5x1 h.g20.c3667 (neg2 b72) (neg2 b55) (neg2 b62) b68
  have b75 : ¬ v 75 := u4x0 h.g21.c3757 b40 (neg2 b62) b68
  have b44 : ¬ v 44 := u4x3 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37)
  have b51 : ¬ v 51 := u5x0 h.g47.c8196 b14 b75 (neg2 b84) b49
  exact u4x4 h.g23.c4040 b44 b51 b48 (neg2 b70)

theorem d13030 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u5x0 (d13027 v h) (neg2 b70) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b49 : ¬ v 49 := u5x0 (d13019 v h) (neg2 b70) (neg2 b43) b34 b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b62 : v 62 := u9x0 (d13028 v h) b8 b14 b49 (neg2 b47) (neg2 b84) b48 b34 b7
  have b68 : v 68 := u9x0 (d13029 v h) (neg2 b62) b14 b49 b40 (neg2 b84) b48 (neg2 b70) (neg2 b43)
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b90 : ¬ v 90 := u4x0 h.g18.c3473 b34 b56 (neg2 b68)
  have b75 : v 75 := u5x2 h.g46.c8169 (neg2 b50) b7 (neg2 b84) b49
  exact u4x4 h.g40.c7342 (neg2 b62) b40 (neg2 b75) b90

theorem d13031 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 37 ∨ ¬ v 44 ∨ v 13 ∨ v 56 ∨ v 40 ∨ ¬ v 47 ∨ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b65 : v 65 := u4x3 h.g19.c3568 b37 b40 (neg2 b62)
  have b90 : ¬ v 90 := u4x0 h.g10.c1691 b13 b56 (neg2 b65)
  have b33 : v 33 := u5x2 h.g40.c7345 (neg2 b62) b40 b83 b90
  have b30 : v 30 := u5x2 h.g32.c5563 (neg2 b62) b37 b83 b90
  exact u4x4 h.g3.c408 (neg2 b30) (neg2 b44) (neg2 b33) (neg2 b47)

theorem d13032 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b48 : ¬ v 48 := u5x0 (d13011 v h) (neg2 b70) (neg2 b43) b34 b7
  have b41 : v 41 := u4x3 h.g45.c8055 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b49 : ¬ v 49 := u5x0 (d13019 v h) (neg2 b70) (neg2 b43) b34 b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b42 : v 42 := u5x0 (d13027 v h) (neg2 b70) (neg2 b43) b34 b7
  have b13 : ¬ v 13 := u5x0 (d13030 v h) (neg2 b70) (neg2 b43) b34 b7
  have b79 : v 79 := u4x2 h.g42.c7617 b13 b34 b48
  have b44 : v 44 := u4x1 h.g32.c5766 (neg2 b70) b77 (neg2 b79)
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b62 : ¬ v 62 := u8x0 (d13031 v h) b37 (neg2 b44) b13 b56 b40 (neg2 b47) b83
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b2 : ¬ v 2 := u4x0 h.g1.c114 (neg2 b44) (neg2 b5) (neg2 b47)
  have b91 : v 91 := u7x1 (d13026 v h) (neg2 b79) (neg2 b64) (neg2 b5) b77 (neg2 b47) (neg2 b70)
  have b86 : ¬ v 86 := u5x4 h.g32.c5603 (neg2 b64) b2 b77 (neg2 b79)
  have b63 : v 63 := u5x3 h.g8.c1064 (neg2 b91) b7 b56 (neg2 b64)
  have b6 : v 6 := u5x3 h.g8.c1070 (neg2 b91) b7 b56 (neg2 b64)
  have b14 : v 14 := u4x1 h.g10.c1719 (neg2 b91) b56 b13
  have b76 : v 76 := u4x2 h.g49.c8520 (neg2 b63) b49 (neg2 b84)
  have b8 : ¬ v 8 := u4x0 h.g1.c195 (neg2 b36) (neg2 b14) (neg2 b42)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b51 : ¬ v 51 := u4x2 h.g9.c1321 (neg2 b76) b13 b68
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b65 : ¬ v 65 := u4x3 h.g8.c1097 b8 b50 b13
  have b78 : ¬ v 78 := u4x2 h.g27.c4513 b8 b29 b86
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b58 : v 58 := u4x2 h.g4.c443 b2 b51 (neg2 b64)
  have b33 : ¬ v 33 := u4x1 h.g1.c188 (neg2 b12) (neg2 b14) (neg2 b35)
  have b30 : v 30 := u4x0 h.g15.c3067 b51 b34 b65
  have b85 : ¬ v 85 := u5x4 h.g29.c4799 (neg2 b58) b8 (neg2 b71) b83
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  have b89 : ¬ v 89 := u4x3 h.g41.c7541 (neg2 b69) b40 b33
  have b32 : v 32 := u7x0 (d12775 v h) b78 b85 (neg2 b6) b89 (neg2 b41) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c407 (neg2 b30) (neg2 b44) (neg2 b32)
  exact u4x4 h.g38.c7065 (neg2 b70) b46 b77 b39

theorem d13033 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ v 75 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 55 ∨ ¬ v 47 ∨ v 70 ∨ ¬ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b2 : ¬ v 2 := u4x0 h.g1.c114 (neg2 b44) (neg2 b5) (neg2 b47)
  have b89 : v 89 := u4x3 h.g32.c5362 (neg2 b55) b37 b75
  have b30 : v 30 := u4x1 h.g31.c5164 b2 b37 b85
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  exact u4x4 h.g3.c408 (neg2 b30) (neg2 b44) (neg2 b33) (neg2 b47)

theorem d13034 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 62 ∨ ¬ v 84 ∨ ¬ v 47 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b79 : v 79 := u4x2 h.g42.c7617 b13 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b42 : v 42 := u4x1 h.g47.c8307 (neg2 b55) b75 b49
  have b44 : ¬ v 44 := u9x0 (d13033 v h) b75 b85 (neg2 b5) (neg2 b55) (neg2 b47) b70 (neg2 b43) b34
  have b37 : v 37 := u4x1 h.g32.c5364 (neg2 b55) b75 b44
  have b30 : v 30 := u4x1 h.g32.c5352 (neg2 b54) (neg2 b79) b44
  exact u4x4 h.g3.c389 (neg2 b30) (neg2 b37) (neg2 b35) (neg2 b42)

theorem d13035 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 84 ∨ ¬ v 47 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b49 : v 49 := u8x0 (d13034 v h) b62 (neg2 b84) (neg2 b47) b13 (neg2 b43) b34 b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  exact u6x6 (d12758 v h) b33 b40 b70 (neg2 b55) b34 b42

theorem d13036 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 47 ∨ v 70 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  exact u6x6 (d12758 v h) b33 b40 b70 (neg2 b55) b34 b42

theorem d13037 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 84 ∨ ¬ v 47 ∨ ¬ v 79 ∨ v 70 ∨ ¬ v 35 ∨ ¬ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b49 : ¬ v 49 := u7x0 (d13036 v h) (neg2 b55) (neg2 b47) b70 (neg2 b35) (neg2 b43) b34
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b75 : ¬ v 75 := u4x2 h.g40.c7342 (neg2 b62) b40 b90
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b42 : v 42 := u4x1 h.g47.c8307 (neg2 b55) b75 b49
  have b37 : v 37 := u4x1 h.g32.c5362 (neg2 b55) b75 b89
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b30 : ¬ v 30 := u4x0 h.g3.c389 (neg2 b37) (neg2 b35) (neg2 b42)
  exact u5x5 h.g32.c5332 (neg2 b54) b30 b75 (neg2 b79) b89

theorem d13038 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 47 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b79 : v 79 := u4x2 h.g42.c7617 b13 b34 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b62 : v 62 := u7x0 (d13035 v h) (neg2 b84) (neg2 b47) b13 (neg2 b43) b34 b7
  have b55 : ¬ v 55 := u9x0 (d13037 v h) (neg2 b62) (neg2 b84) (neg2 b47) (neg2 b79) b70 (neg2 b35) (neg2 b43) b34
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  exact u4x4 h.g40.c7351 (neg2 b62) b40 b33 b90

theorem d13039 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 55 ∨ ¬ v 47 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b84 : ¬ v 84 := u6x0 (d13038 v h) (neg2 b47) b13 (neg2 b43) b34 b7
  have b65 : ¬ v 65 := u5x0 h.g44.c7914 b13 b34 b84 b48
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b79 : v 79 := u4x2 h.g42.c7617 b13 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b41 : v 41 := u4x2 h.g42.c7623 b13 b34 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b30 : v 30 := u4x0 h.g15.c3085 b33 b34 b65
  have b85 : ¬ v 85 := u5x0 h.g18.c3355 b29 b33 b34 b70
  have b62 : ¬ v 62 := u5x0 h.g40.c7345 b40 b33 b83 b90
  have b44 : ¬ v 44 := u4x1 h.g3.c410 (neg2 b30) (neg2 b35) (neg2 b49)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b2 : v 2 := u5x1 h.g6.c741 (neg2 b79) b55 b62 b7
  have b69 : v 69 := u5x4 h.g25.c4336 (neg2 b79) b44 b55 b48
  have b37 : v 37 := u4x1 h.g32.c5742 (neg2 b69) b77 b44
  exact u4x4 h.g0.c94 (neg2 b2) (neg2 b37) (neg2 b6) (neg2 b41)

theorem d13040 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 47 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b84 : ¬ v 84 := u6x0 (d13038 v h) (neg2 b47) b13 (neg2 b43) b34 b7
  have b65 : ¬ v 65 := u5x0 h.g44.c7914 b13 b34 b84 b48
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b79 : v 79 := u4x2 h.g42.c7617 b13 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b49 : ¬ v 49 := u7x0 (d13039 v h) b55 (neg2 b47) b13 (neg2 b43) b34 b7
  have b44 : v 44 := u5x1 h.g25.c4338 (neg2 b79) b55 b48 b49
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b62 : ¬ v 62 := u4x2 h.g19.c3568 b37 b40 b65
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b2 : v 2 := u5x1 h.g6.c741 (neg2 b79) b55 b62 b7
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b5 : ¬ v 5 := u4x2 h.g1.c114 (neg2 b2) (neg2 b44) (neg2 b47)
  have b61 : v 61 := u4x1 (d11614 v h) (neg2 b71) b5 b7
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  exact u4x4 h.g18.c3472 (neg2 b90) b34 b56 b70

theorem d13041 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 49 ∨ v 65 ∨ ¬ v 47 ∨ v 13 ∨ v 70 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b51 : ¬ v 51 := u4x2 h.g10.c1699 (neg2 b90) b13 b70
  have b44 : v 44 := u4x0 h.g23.c4050 (neg2 b56) b48 b49
  have b30 : ¬ v 30 := u4x0 h.g3.c408 (neg2 b44) (neg2 b33) (neg2 b47)
  exact u4x4 h.g15.c3067 b30 b51 b34 b65

theorem d13042 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 75 ∨ v 90 ∨ ¬ v 55 ∨ v 65 ∨ ¬ v 47 ∨ v 83 ∨ v 13 ∨ v 70 ∨ ¬ v 43 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b65 : ¬ v 65 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b89 : v 89 := u4x3 h.g32.c5362 (neg2 b55) b37 b75
  have b58 : v 58 := u4x2 h.g19.c3565 b37 b40 b65
  have b12 : v 12 := u4x1 h.g10.c1681 (neg2 b89) b13 b70
  have b8 : v 8 := u5x1 h.g29.c4807 (neg2 b58) b29 b83 b90
  exact u4x4 h.g1.c214 (neg2 b8) (neg2 b43) (neg2 b12) (neg2 b47)

theorem d13043 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b79 : v 79 := u4x2 h.g42.c7617 b13 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b84 : ¬ v 84 := u6x0 (d13038 v h) (neg2 b47) b13 (neg2 b43) b34 b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b65 : ¬ v 65 := u5x0 h.g44.c7914 b13 b34 b84 b48
  have b55 : v 55 := u6x0 (d13040 v h) (neg2 b47) b13 (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u7x0 (d13036 v h) (neg2 b55) (neg2 b47) b70 (neg2 b35) (neg2 b43) b34
  have b90 : ¬ v 90 := u7x0 (d13041 v h) b49 b65 (neg2 b47) b13 b70 b34
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b42 : v 42 := u4x1 h.g47.c8307 (neg2 b55) b75 b49
  have b37 : v 37 := u11x0 (d13042 v h) b75 b90 (neg2 b55) b65 (neg2 b47) b83 b13 b70 (neg2 b43) b29
  have b30 : ¬ v 30 := u4x0 h.g3.c389 (neg2 b37) (neg2 b35) (neg2 b42)
  have b44 : ¬ v 44 := u4x3 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37)
  have b54 : ¬ v 54 := u4x1 h.g15.c3076 b30 b34 b65
  have b51 : v 51 := u4x1 h.g15.c3067 b30 b34 b65
  have b56 : ¬ v 56 := u4x0 h.g32.c5406 b44 b30 (neg2 b79)
  have b72 : ¬ v 72 := u5x0 h.g24.c4141 b44 b54 b61 b68
  have b2 : v 2 := u4x0 h.g31.c5163 b30 (neg2 b79) b44
  have b71 : ¬ v 71 := u4x1 (d11613 v h) b61 b7 b54
  have b82 : v 82 := u5x3 h.g43.c7725 (neg2 b51) b13 b34 b48
  have b9 : v 9 := u5x1 h.g32.c5271 (neg2 b51) b30 (neg2 b79) b44
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b86 : ¬ v 86 := u5x0 h.g18.c3364 b30 b56 b34 b70
  have b12 : v 12 := u4x0 h.g38.c7117 b72 b40 b86
  have b5 : v 5 := u4x0 h.g38.c7087 b71 (neg2 b82) b85
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b9) (neg2 b5) (neg2 b12)

theorem d13044 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 47 ∨ v 83 ∨ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b82 : ¬ v 82 := u4x0 h.g26.c4437 b47 b48 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b50 : ¬ v 50 := u5x0 h.g46.c8166 b7 b75 b82 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b91 : ¬ v 91 := u4x0 h.g8.c1065 b7 b56 b63
  exact u4x4 (d11710 v h) b91 (neg2 b64) b29 b84

theorem d13045 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 55 ∨ v 42 ∨ ¬ v 49 ∨ v 47 ∨ v 13 ∨ v 70 ∨ ¬ v 35 ∨ v 34 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b65 : ¬ v 65 := u5x0 h.g44.c7914 b13 b34 b84 b48
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b44 : v 44 := u4x0 h.g23.c4057 b47 b48 b65
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b91 : ¬ v 91 := u4x3 h.g47.c8306 (neg2 b55) b42 b75
  have b89 : v 89 := u4x3 h.g47.c8305 (neg2 b55) b42 b75
  have b30 : ¬ v 30 := u4x0 h.g3.c410 (neg2 b44) (neg2 b35) (neg2 b49)
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b40 : v 40 := u4x1 h.g22.c3943 (neg2 b89) b63 b70
  have b12 : v 12 := u4x1 h.g10.c1681 (neg2 b89) b13 b70
  have b51 : v 51 := u4x1 h.g15.c3067 b30 b34 b65
  have b8 : v 8 := u4x0 h.g8.c1105 (neg2 b51) b13 b64
  exact u4x4 h.g1.c193 (neg2 b8) (neg2 b36) (neg2 b12) (neg2 b40)

theorem d13046 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 14 ∨ ¬ v 33 ∨ ¬ v 89 ∨ v 47 ∨ v 83 ∨ ¬ v 41 ∨ v 13 ∨ v 70 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b12 : v 12 := u4x1 h.g10.c1681 (neg2 b89) b13 b70
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b5 : v 5 := u4x1 h.g8.c1029 (neg2 b89) b63 b7
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b78 : v 78 := u6x1 (d12590 v h) (neg2 b41) (neg2 b40) (neg2 b5) (neg2 b33) b48
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b50 : v 50 := u4x1 h.g8.c1098 b8 b13 b14
  exact u4x4 (d11674 v h) (neg2 b50) (neg2 b78) b6 b7

theorem d13047 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : ¬ v 47 := u5x0 (d13043 v h) b13 (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b41 : v 41 := u4x2 h.g42.c7623 b13 b34 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b12 : v 12 := u4x1 h.g10.c1681 (neg2 b89) b13 b70
  have b14 : ¬ v 14 := u4x2 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b35)
  have b76 : v 76 := u10x0 (d13046 v h) b14 (neg2 b33) (neg2 b89) b47 b83 (neg2 b41) b13 b70 b7
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b54 : v 54 := u4x2 h.g9.c1314 (neg2 b76) b13 b14
  exact u4x4 h.g15.c3050 b29 (neg2 b54) b34 (neg2 b68)

theorem d13048 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b89 : ¬ v 89 := u5x0 (d13047 v h) b13 (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b47 : ¬ v 47 := u5x0 (d13043 v h) b13 (neg2 b43) b34 b7
  have b49 : v 49 := u6x0 (d13044 v h) b47 b83 b48 b34 b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b41 : v 41 := u4x2 h.g42.c7623 b13 b34 b48
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b84 : v 84 := u10x0 (d13045 v h) (neg2 b55) b42 (neg2 b49) b47 b13 b70 (neg2 b35) b34 b29
  have b75 : v 75 := u5x2 h.g47.c8302 (neg2 b55) b42 (neg2 b84) b89
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b63 : ¬ v 63 := u4x0 h.g40.c7365 b47 (neg2 b75) b83
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b6 : v 6 := u4x3 h.g7.c891 (neg2 b84) b7 (neg2 b50)
  have b85 : ¬ v 85 := u4x3 (d11551 v h) (neg2 b50) b63 b7
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  have b40 : v 40 := u7x6 (d12128 v h) b47 (neg2 b50) b48 (neg2 b55) b7 (neg2 b84)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d13049 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 55 ∨ v 89 ∨ v 47 ∨ v 13 ∨ v 48 ∨ ¬ v 35 ∨ v 34 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b33 : v 33 := u4x1 h.g15.c3059 b29 b34 (neg2 b68)
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b82 : v 82 := u4x2 (d11716 v h) b89 (neg2 b50) b29
  have b14 : v 14 := u4x1 h.g9.c1530 (neg2 b84) b55 b13
  have b12 : v 12 := u4x0 h.g38.c7125 (neg2 b75) (neg2 b82) b47
  exact u4x4 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b14) (neg2 b35)

theorem d13050 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b47 : ¬ v 47 := u5x0 (d13043 v h) b13 (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u5x0 (d13047 v h) b13 (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b49 : v 49 := u6x0 (d13044 v h) b47 b83 b48 b34 b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b55 : ¬ v 55 := u5x0 (d13048 v h) b13 (neg2 b43) b34 b7
  have b75 : ¬ v 75 := u9x0 (d13049 v h) b55 b89 b47 b13 b48 (neg2 b35) b34 b29
  have b50 : ¬ v 50 := u5x0 h.g46.c8170 b7 b75 b42 b89
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b62 : v 62 := u5x3 h.g7.c875 (neg2 b84) b7 b55 (neg2 b64)
  have b14 : v 14 := u4x1 h.g9.c1530 (neg2 b84) b55 b13
  have b90 : v 90 := u4x3 h.g48.c8494 (neg2 b62) b42 b76
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b12 : v 12 := u4x2 h.g10.c1708 (neg2 b90) b13 b70
  exact u4x4 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b14) (neg2 b35)

theorem d13051 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b41 : v 41 := u4x2 h.g42.c7623 b13 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7620 b13 b34 b48
  have b47 : ¬ v 47 := u5x0 (d13043 v h) b13 (neg2 b43) b34 b7
  have b49 : v 49 := u6x0 (d13044 v h) b47 b83 b48 b34 b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b89 : ¬ v 89 := u5x0 (d13047 v h) b13 (neg2 b43) b34 b7
  have b55 : ¬ v 55 := u5x0 (d13048 v h) b13 (neg2 b43) b34 b7
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b75 : ¬ v 75 := u9x0 (d13049 v h) b55 b89 b47 b13 b48 (neg2 b35) b34 b29
  have b50 : ¬ v 50 := u5x0 h.g46.c8170 b7 b75 b42 b89
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b84 : ¬ v 84 := u5x0 (d13050 v h) b13 (neg2 b43) b34 b7
  have b91 : v 91 := u4x0 (d11710 v h) (neg2 b64) b29 b84
  have b40 : v 40 := u5x2 h.g22.c3997 (neg2 b91) b42 b63 b70
  have b5 : v 5 := u5x2 h.g8.c1082 (neg2 b91) b7 b63 (neg2 b64)
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d13052 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ ¬ v 64 ∨ v 42 ∨ v 84 ∨ ¬ v 6 ∨ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b91 : v 91 := u4x0 (d11710 v h) (neg2 b64) b29 b84
  have b77 : ¬ v 77 := u4x1 h.g46.c8072 b7 b42 (neg2 b91)
  have b5 : v 5 := u5x1 h.g40.c7383 (neg2 b64) b77 b84 b47
  have b82 : ¬ v 82 := u7x0 (d12713 v h) b77 (neg2 b6) b48 b47 b62 b7
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b40 : v 40 := u8x6 (d12177 v h) b48 b82 (neg2 b91) b47 b7 b84 b34
  have b41 : v 41 := u4x3 h.g22.c3987 (neg2 b91) b42 b56
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d13053 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 76 ∨ v 42 ∨ v 84 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b91 : v 91 := u4x0 (d11710 v h) (neg2 b64) b29 b84
  have b85 : ¬ v 85 := u4x0 (d11712 v h) b29 b84 (neg2 b64)
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b62 : ¬ v 62 := u4x0 h.g48.c8495 b42 b76 (neg2 b91)
  have b47 : v 47 := u9x0 (d13052 v h) b62 (neg2 b64) b42 b84 (neg2 b6) b48 b34 b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  have b41 : v 41 := u5x3 h.g22.c4003 (neg2 b91) b42 b40 b70
  have b49 : v 49 := u4x1 h.g49.c8523 (neg2 b63) b76 b42
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  exact u5x5 h.g9.c1189 (neg2 b71) b8 b12 b61 b68

theorem d13054 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 50 ∨ v 54 ∨ ¬ v 33 ∨ v 76 ∨ v 42 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b61 : v 61 := u4x0 (d11613 v h) (neg2 b71) b7 b54
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b85 : ¬ v 85 := u4x3 (d11551 v h) (neg2 b50) b63 b7
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b56 : ¬ v 56 := u8x0 (d12580 v h) b85 (neg2 b47) b78 b49 (neg2 b33) b48 b42
  exact u4x4 h.g18.c3472 (neg2 b90) b34 b56 b70

theorem d13055 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 89 ∨ ¬ v 6 ∨ ¬ v 13 ∨ v 70 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : v 5 := u4x1 h.g8.c1029 (neg2 b89) b63 b7
  have b12 : v 12 := u4x1 h.g10.c1675 (neg2 b89) b63 b70
  exact u4x4 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6) (neg2 b13)

theorem d13056 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 42 ∨ v 84 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : ¬ v 64 := u8x0 (d13053 v h) b76 b42 b84 (neg2 b6) (neg2 b43) b34 b7
  have b33 : v 33 := u4x1 h.g15.c3058 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b47 : ¬ v 47 := u10x0 (d13054 v h) (neg2 b50) b54 (neg2 b33) b76 b42 b55 (neg2 b43) b34 b7
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b89 : v 89 := u5x4 h.g46.c8170 (neg2 b50) b7 b75 b42
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b63 : v 63 := u6x0 (d13055 v h) (neg2 b89) (neg2 b6) (neg2 b13) b70 b7
  have b82 : ¬ v 82 := u4x3 h.g40.c7359 (neg2 b63) b47 b76
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b41 : v 41 := u5x0 (d12381 v h) b54 (neg2 b69) b48 b42
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b12 : ¬ v 12 := u4x0 h.g1.c208 (neg2 b40) (neg2 b13) (neg2 b41)
  exact u4x4 h.g8.c1108 b8 b12 b57 b64

theorem d13057 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 84 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b76 : v 76 := u7x0 (d13056 v h) b42 b84 b55 (neg2 b43) b34 b7
  have b56 : ¬ v 56 := u4x2 h.g25.c4264 (neg2 b76) b48 b68
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b12 : v 12 := u5x2 h.g9.c1189 (neg2 b71) b8 b61 b68
  exact u4x4 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6) (neg2 b13)

theorem d13058 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 5 ∨ v 40 ∨ v 83 ∨ v 70 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  exact u4x4 (d11614 v h) (neg2 b71) b61 b5 b7

theorem d13059 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ v 83 ∨ v 49 ∨ v 68 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b47 : v 47 := u6x1 (d13044 v h) b49 b83 b48 b34 b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b5 : ¬ v 5 := u4x0 h.g0.c19 (neg2 b12) (neg2 b6) (neg2 b13)
  have b56 : v 56 := u7x0 (d13058 v h) b5 b40 b83 b70 b34 b7
  have b77 : ¬ v 77 := u4x0 h.g25.c4293 b49 (neg2 b56) b48
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b44 : v 44 := u4x0 h.g23.c4050 (neg2 b56) b48 b49
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b63 : ¬ v 63 := u6x1 (d12168 v h) (neg2 b56) b68 b48 b49 b34
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b10 : ¬ v 10 := u4x0 h.g1.c223 (neg2 b45) (neg2 b12) (neg2 b47)
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b91 : ¬ v 91 := u5x0 h.g8.c1081 b7 b5 b63 b70
  have b65 : ¬ v 65 := u5x0 h.g34.c6280 b10 b77 b38 b91
  exact u4x4 h.g19.c3568 b37 b40 (neg2 b62) b65

theorem d13060 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 12 ∨ v 83 ∨ ¬ v 42 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4266 b48 (neg2 b56) b49
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b57 : ¬ v 57 := u5x0 h.g48.c8355 b7 b76 b83 b49
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  exact u4x4 h.g8.c1110 b8 b12 b57 b14

theorem d13061 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 90 ∨ v 56 ∨ v 40 ∨ v 83 ∨ v 49 ∨ v 84 ∨ v 55 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b91 : ¬ v 91 := u4x0 h.g8.c1065 b7 b56 b63
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  exact u4x4 (d11613 v h) b61 (neg2 b71) b7 b54

theorem d13062 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b42 : v 42 := u6x0 (d13057 v h) b84 b55 (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b47 : v 47 := u6x1 (d13044 v h) b49 b83 b48 b34 b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b12 : ¬ v 12 := u8x0 (d13059 v h) b83 b49 b68 (neg2 b6) (neg2 b43) b34 b7
  have b56 : ¬ v 56 := u7x0 (d13060 v h) b12 b83 (neg2 b42) (neg2 b43) b34 b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b76 : v 76 := u10x0 (d13061 v h) b90 b56 b40 b83 b49 b84 b55 b34 b7
  have b41 : v 41 := u4x1 h.g21.c3787 (neg2 b76) b40 b68
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  exact u4x4 h.g8.c1110 b8 b12 b57 b14

theorem d13063 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 71 ∨ v 12 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b8 : v 8 := u5x1 h.g9.c1189 (neg2 b71) b12 b61 b68
  exact u4x4 h.g1.c194 (neg2 b8) (neg2 b36) (neg2 b13) (neg2 b41)

theorem d13064 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 12 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b84 : v 84 := u5x0 (d13062 v h) b55 (neg2 b43) b34 b7
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b76 : v 76 := u5x2 h.g48.c8491 (neg2 b62) b42 (neg2 b84) b90
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b61 : v 61 := u6x0 (d13063 v h) (neg2 b71) b12 (neg2 b43) b34 b7
  have b83 : v 83 := u5x3 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b90
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7809 b34 (neg2 b83) b48
  exact u4x4 h.g25.c4255 (neg2 b76) b48 b54 b68

theorem d13065 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b84 : v 84 := u5x0 (d13062 v h) b55 (neg2 b43) b34 b7
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b57 : ¬ v 57 := u4x3 h.g7.c879 (neg2 b84) b7 b55
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b56 : v 56 := u6x0 (d13064 v h) b12 b55 (neg2 b43) b34 b7
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b65 : ¬ v 65 := u4x3 h.g8.c1109 b8 b12 b57
  have b44 : v 44 := u4x0 h.g23.c4048 (neg2 b56) b48 b65
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b30 : ¬ v 30 := u4x0 h.g3.c410 (neg2 b44) (neg2 b35) (neg2 b49)
  have b54 : ¬ v 54 := u4x1 h.g15.c3076 b30 b34 b65
  have b86 : ¬ v 86 := u4x3 h.g32.c5570 (neg2 b62) b37 b30
  have b72 : ¬ v 72 := u5x0 h.g20.c3660 b37 b54 (neg2 b62) b42
  exact u4x4 h.g38.c7114 b12 b72 (neg2 b82) b86

theorem d13066 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 77 ∨ v 5 ∨ v 42 ∨ ¬ v 62 ∨ v 70 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u4x0 h.g22.c3946 b40 (neg2 b62) b70
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  have b91 : ¬ v 91 := u5x0 h.g22.c4000 b42 b40 (neg2 b62) b70
  have b64 : ¬ v 64 := u5x0 h.g40.c7387 b5 b77 b40 b91
  have b50 : ¬ v 50 := u5x0 h.g46.c8170 b7 b75 b42 b89
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d13067 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b12 : v 12 := u5x0 (d13065 v h) b55 (neg2 b43) b34 b7
  have b5 : ¬ v 5 := u4x0 h.g0.c19 (neg2 b12) (neg2 b6) (neg2 b13)
  have b84 : v 84 := u5x0 (d13062 v h) b55 (neg2 b43) b34 b7
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b40 : v 40 := u8x0 (d13066 v h) b77 b5 b42 (neg2 b62) b70 b34 b7
  have b41 : ¬ v 41 := u4x3 h.g1.c208 (neg2 b12) (neg2 b40) (neg2 b13)
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b90 : ¬ v 90 := u5x0 h.g22.c3957 b41 b56 (neg2 b62) b42
  exact u4x4 h.g48.c8494 (neg2 b62) b42 b76 b90

theorem d13068 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b84 : v 84 := u5x0 (d13062 v h) b55 (neg2 b43) b34 b7
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b12 : v 12 := u5x0 (d13065 v h) b55 (neg2 b43) b34 b7
  have b5 : ¬ v 5 := u4x0 h.g0.c19 (neg2 b12) (neg2 b6) (neg2 b13)
  have b54 : v 54 := u5x0 (d13067 v h) b55 (neg2 b43) b34 b7
  have b64 : v 64 := u4x3 h.g15.c3049 b29 (neg2 b54) b34
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b40 : ¬ v 40 := u4x1 h.g1.c208 (neg2 b12) (neg2 b13) (neg2 b41)
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b91 : ¬ v 91 := u5x0 h.g22.c4000 b42 b40 (neg2 b62) b70
  exact u5x5 h.g40.c7387 (neg2 b64) b5 b77 b40 b91

theorem d13069 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 14 ∨ v 42 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b90 : ¬ v 90 := u4x0 h.g18.c3481 b34 (neg2 b54) b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3346 b29 (neg2 b54) b34 b70
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b50 : v 50 := u4x1 h.g8.c1092 b8 b57 b14
  exact u4x4 (d11615 v h) (neg2 b71) b61 (neg2 b50) b7

theorem d13070 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 50 ∨ v 90 ∨ v 54 ∨ v 42 ∨ v 8 ∨ ¬ v 41 ∨ ¬ v 55 ∨ v 70 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b58 : ¬ v 58 := u5x0 h.g29.c4807 b8 b29 b83 b90
  have b71 : ¬ v 71 := u4x1 (d11613 v h) b61 b7 b54
  have b37 : v 37 := u4x0 h.g19.c3558 (neg2 b55) b58 b42
  have b2 : v 2 := u4x0 h.g4.c453 (neg2 b50) b58 b7
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b6 : ¬ v 6 := u4x2 h.g0.c94 (neg2 b2) (neg2 b37) (neg2 b41)
  exact u4x4 (d11662 v h) (neg2 b50) b6 (neg2 b85) b70

theorem d13071 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 22 ∨ v 26 ∨ v 15 ∨ v 19 ∨ ¬ v 27 ∨ ¬ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u4x3 h.g10.c1758 b15 b19 b57
  have b28 : v 28 := u4x3 h.g12.c2406 b22 b26 b57
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d13072 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 42 ∨ ¬ v 12 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7674 b34 (neg2 b83) b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7863 b48 b34 (neg2 b83)
  have b5 : ¬ v 5 := u4x0 h.g0.c19 (neg2 b12) (neg2 b6) (neg2 b13)
  have b19 : ¬ v 19 := u4x1 h.g1.c145 (neg2 b12) (neg2 b13) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b26 : ¬ v 26 := u4x1 h.g1.c166 (neg2 b12) (neg2 b13) (neg2 b27)
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b57 : v 57 := u7x0 (d13071 v h) b22 b26 b15 b19 (neg2 b27) (neg2 b20)
  exact u4x4 (d11646 v h) (neg2 b57) (neg2 b71) b5 b7

theorem d13073 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 83 ∨ v 54 ∨ v 14 ∨ v 42 ∨ v 8 ∨ ¬ v 41 ∨ ¬ v 55 ∨ v 70 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b50 : ¬ v 50 := u10x1 (d13070 v h) b83 b90 b54 b42 b8 (neg2 b41) (neg2 b55) b70 b7
  exact u4x4 h.g8.c1092 b8 b50 b57 b14

theorem d13074 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 82 ∨ v 42 ∨ v 40 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b62 : v 62 := u4x2 h.g6.c840 (neg2 b82) b5 b7
  have b77 : ¬ v 77 := u4x0 h.g21.c3804 b42 (neg2 b55) (neg2 b62)
  exact u8x8 (d13066 v h) b40 b77 b5 b42 (neg2 b62) b70 b34 b7

theorem d13075 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 12 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b40 : ¬ v 40 := u4x1 h.g1.c208 (neg2 b12) (neg2 b13) (neg2 b41)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : v 33 := u6x0 (d12758 v h) b40 b70 (neg2 b55) b34 b42
  have b14 : ¬ v 14 := u4x2 h.g1.c188 (neg2 b12) (neg2 b33) (neg2 b35)
  have b54 : ¬ v 54 := u6x0 (d13069 v h) b14 b42 (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u6x0 (d13072 v h) b42 (neg2 b12) (neg2 b43) b34 b7
  have b90 : v 90 := u10x0 (d13073 v h) b83 b54 b14 b42 b8 (neg2 b41) (neg2 b55) b70 b7
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b82 : v 82 := u5x3 h.g44.c7859 (neg2 b56) b48 b34 (neg2 b90)
  have b5 : v 5 := u7x0 (d13074 v h) (neg2 b82) b42 b40 (neg2 b43) b34 b7
  have b6 : ¬ v 6 := u4x2 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b13)
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b71 : ¬ v 71 := u4x1 (d11660 v h) b54 b7 b6
  have b85 : ¬ v 85 := u4x3 h.g27.c4514 b8 b29 (neg2 b78)
  exact u4x4 h.g45.c8062 b7 b71 b42 b85

theorem d13076 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 49 ∨ v 40 ∨ ¬ v 55 ∨ v 70 ∨ ¬ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b33 : v 33 := u4x2 h.g18.c3490 (neg2 b90) b34 b70
  have b82 : v 82 := u5x3 h.g44.c7859 (neg2 b56) b48 b34 (neg2 b90)
  have b83 : ¬ v 83 := u4x0 h.g26.c4455 b48 (neg2 b56) b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4266 b48 (neg2 b56) b49
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b47 : v 47 := u4x1 h.g26.c4437 (neg2 b82) b48 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  exact u4x4 h.g33.c6028 (neg2 b55) b38 b31 b89

theorem d13077 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 49 ∨ v 40 ∨ ¬ v 55 ∨ v 70 ∨ ¬ v 43 ∨ v 34 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b90 : ¬ v 90 := u7x0 (d13076 v h) b49 b40 (neg2 b55) b70 (neg2 b43) b34
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b83 : ¬ v 83 := u4x0 h.g26.c4455 b48 (neg2 b56) b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4482 b49 (neg2 b56) b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4266 b48 (neg2 b56) b49
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  exact u4x4 h.g33.c6010 (neg2 b55) b38 b75 b89

theorem d13078 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 12 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b40 : ¬ v 40 := u4x1 h.g1.c208 (neg2 b12) (neg2 b13) (neg2 b41)
  have b42 : v 42 := u5x0 (d13075 v h) (neg2 b12) (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b56 : ¬ v 56 := u8x0 (d13077 v h) b49 b40 (neg2 b55) b70 (neg2 b43) b34 b29
  have b90 : ¬ v 90 := u7x0 (d13076 v h) b49 b40 (neg2 b55) b70 (neg2 b43) b34
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b58 : ¬ v 58 := u5x0 h.g29.c4807 b8 b29 b83 b90
  have b47 : v 47 := u6x1 (d13044 v h) b49 b83 b48 b34 b7
  have b5 : v 5 := u7x1 (d13058 v h) b56 b40 b83 b70 b34 b7
  have b51 : ¬ v 51 := u4x1 h.g8.c1101 b8 b57 b14
  have b44 : v 44 := u4x0 h.g23.c4035 b51 b58 b49
  have b6 : ¬ v 6 := u4x2 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b13)
  have b2 : ¬ v 2 := u4x0 h.g1.c114 (neg2 b44) (neg2 b5) (neg2 b47)
  exact u4x4 h.g4.c450 b2 b51 b6 b7

theorem d13079 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b42 : v 42 := u5x0 (d13075 v h) (neg2 b12) (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b83 : v 83 := u5x0 (d13078 v h) (neg2 b12) (neg2 b43) b34 b7
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b5 : ¬ v 5 := u4x0 h.g0.c19 (neg2 b12) (neg2 b6) (neg2 b13)
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b19 : ¬ v 19 := u4x1 h.g1.c145 (neg2 b12) (neg2 b13) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b57 : ¬ v 57 := u5x0 (d10379 v h) b68 b7 b49 b5
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d13080 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 58 ∨ v 49 ∨ v 68 ∨ ¬ v 6 ∨ v 12 ∨ v 8 ∨ ¬ v 41 ∨ ¬ v 55 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b57 : ¬ v 57 := u5x0 (d10379 v h) b68 b7 b49 b5
  have b2 : v 2 := u4x0 h.g4.c462 b5 b58 b7
  have b65 : ¬ v 65 := u4x3 h.g8.c1109 b8 b12 b57
  have b37 : ¬ v 37 := u4x1 h.g0.c94 (neg2 b2) (neg2 b6) (neg2 b41)
  exact u4x4 h.g19.c3556 b37 (neg2 b55) b58 b65

theorem d13081 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 90 ∨ v 54 ∨ v 68 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 6 ∨ ¬ v 83 ∨ v 12 ∨ v 8 ∨ ¬ v 41 ∨ ¬ v 55 ∨ v 48 ∨ ¬ v 43 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b22 : ¬ v 22 := u4x0 h.g3.c341 (neg2 b36) (neg2 b27) (neg2 b41)
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b47 : v 47 := u4x2 h.g26.c4464 (neg2 b83) b48 b49
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b58 : ¬ v 58 := u5x0 h.g39.c7225 b12 b76 b40 b90
  have b5 : v 5 := u10x0 (d13080 v h) b58 b49 b68 (neg2 b6) b12 b8 (neg2 b41) (neg2 b55) b7
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b57 : v 57 := u7x0 (d13071 v h) b22 b26 b15 b19 (neg2 b27) (neg2 b20)
  have b78 : ¬ v 78 := u4x1 (d11718 v h) (neg2 b57) b90 b29
  have b71 : ¬ v 71 := u4x1 (d11627 v h) (neg2 b57) b54 b7
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d13082 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b12 : ¬ v 12 := u4x0 (d13079 v h) (neg2 b43) b34 b7
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7674 b34 (neg2 b83) b48
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7809 b34 (neg2 b83) b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7863 b48 b34 (neg2 b83)
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b49 : v 49 := u15x0 (d13081 v h) b90 b54 b68 (neg2 b27) (neg2 b20) (neg2 b6) (neg2 b83) b12 b8 (neg2 b41) (neg2 b55) b48 (neg2 b43) b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b47 : ¬ v 47 := u7x2 (d13036 v h) (neg2 b49) (neg2 b55) b70 (neg2 b35) (neg2 b43) b34
  have b57 : ¬ v 57 := u5x0 h.g48.c8359 b7 b76 b42 b90
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b65 : ¬ v 65 := u4x3 h.g8.c1109 b8 b12 b57
  have b58 : ¬ v 58 := u5x3 h.g9.c1192 (neg2 b71) b8 b12 b68
  have b37 : v 37 := u4x0 h.g19.c3557 (neg2 b55) b58 (neg2 b69)
  have b44 : v 44 := u4x0 h.g23.c4057 b47 b48 b65
  exact u4x4 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37) (neg2 b44)

theorem d13083 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 49 ∨ v 12 ∨ ¬ v 55 ∨ v 70 ∨ ¬ v 35 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b37 : ¬ v 37 := u4x2 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b44)
  have b30 : ¬ v 30 := u4x0 h.g3.c410 (neg2 b44) (neg2 b35) (neg2 b49)
  have b58 : v 58 := u4x2 h.g19.c3558 b37 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g32.c5380 (neg2 b55) b37 b30
  exact u4x4 h.g10.c1678 (neg2 b89) b12 (neg2 b58) b70

theorem d13084 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b83 : ¬ v 83 := u4x0 (d13082 v h) (neg2 b43) b34 b7
  have b12 : ¬ v 12 := u4x0 (d13079 v h) (neg2 b43) b34 b7
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b35 : v 35 := u4x0 (d12978 v h) (neg2 b43) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b47 : ¬ v 47 := u7x2 (d13036 v h) (neg2 b49) (neg2 b55) b70 (neg2 b35) (neg2 b43) b34
  have b44 : ¬ v 44 := u7x0 (d13083 v h) (neg2 b49) b12 (neg2 b55) b70 (neg2 b35) (neg2 b43)
  have b65 : v 65 := u4x3 h.g23.c4057 b44 b47 b48
  have b57 : v 57 := u4x2 h.g8.c1109 b8 b12 (neg2 b65)
  have b90 : v 90 := u4x3 (d11624 v h) b83 (neg2 b57) b29
  have b85 : ¬ v 85 := u4x2 (d11623 v h) b83 (neg2 b57) b29
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  exact u4x4 (d11627 v h) (neg2 b57) (neg2 b71) b54 b7

theorem d13085 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : ¬ v 70 := u4x0 (d13032 v h) (neg2 b43) b34 b7
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b13 : v 13 := u4x0 (d13051 v h) (neg2 b43) b34 b7
  have b55 : v 55 := u4x0 (d13068 v h) (neg2 b43) b34 b7
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  have b12 : ¬ v 12 := u4x0 (d13079 v h) (neg2 b43) b34 b7
  have b83 : ¬ v 83 := u4x0 (d13082 v h) (neg2 b43) b34 b7
  have b49 : ¬ v 49 := u4x0 (d13084 v h) (neg2 b43) b34 b7
  have b47 : v 47 := u6x1 (d13044 v h) b49 b83 b48 b34 b7
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u7x0 (d13076 v h) b49 b40 (neg2 b55) b70 (neg2 b43) b34
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  have b14 : v 14 := u4x3 h.g8.c1110 b8 b12 b57
  have b71 : ¬ v 71 := u6x1 (d13063 v h) b61 b12 (neg2 b43) b34 b7
  have b42 : ¬ v 42 := u4x3 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b14)
  exact u4x4 h.g45.c8064 b7 b71 b42 b49

theorem d13086 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b54 : v 54 := u5x2 h.g24.c4122 (neg2 b71) b43 b48 b49
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  exact u4x4 h.g29.c4890 (neg2 b61) b29 b83 b43

theorem d13087 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 83 ∨ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b49 : v 49 := u4x0 (d13086 v h) b48 b34 b7
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b50 : ¬ v 50 := u4x2 (d11615 v h) (neg2 b71) b61 b7
  have b82 : v 82 := u5x3 h.g28.c4692 (neg2 b54) b29 (neg2 b71) b43
  have b5 : v 5 := u4x2 (d11614 v h) (neg2 b71) b61 b7
  have b35 : v 35 := u4x3 h.g15.c3051 b29 (neg2 b54) b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3050 b29 (neg2 b54) b34
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u5x2 h.g24.c4138 (neg2 b71) b43 b48 b68
  have b56 : ¬ v 56 := u5x2 h.g24.c4129 (neg2 b71) b43 b48 b68
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b91 : ¬ v 91 := u4x0 h.g8.c1065 b7 b56 b63
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  exact u5x5 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62 b69

theorem d13088 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : v 49 := u4x0 (d13086 v h) b48 b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b71 : ¬ v 71 := u5x0 (d13087 v h) b83 b48 b34 b7
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b56 : v 56 := u4x0 (d11549 v h) b63 (neg2 b85) b7
  have b5 : v 5 := u4x0 (d11550 v h) b63 b7 (neg2 b85)
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  have b82 : v 82 := u5x3 h.g28.c4754 (neg2 b56) b43 b29 (neg2 b85)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b41 : v 41 := u4x3 h.g44.c7866 (neg2 b56) b48 b34
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b54 : ¬ v 54 := u5x2 h.g17.c3346 (neg2 b85) b29 b34 b70
  have b33 : v 33 := u5x2 h.g18.c3355 (neg2 b85) b29 b34 b70
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  exact u4x4 h.g26.c4435 (neg2 b82) b47 b48 b69

theorem d13089 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b83 : v 83 := u4x0 (d13088 v h) b48 b34 b7
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7809 b34 (neg2 b83) b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8052 b48 b34 (neg2 b83)
  have b56 : ¬ v 56 := u4x0 h.g44.c7863 b48 b34 (neg2 b83)
  have b71 : ¬ v 71 := u5x0 h.g24.c4120 b43 b54 b48 b68
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d13090 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 71 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b49 : v 49 := u4x3 h.g45.c8058 b7 b71 b78
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b57 : ¬ v 57 := u4x0 (d11563 v h) (neg2 b85) b56 b7
  have b6 : v 6 := u4x3 (d11558 v h) (neg2 b85) b56 b7
  have b35 : v 35 := u5x4 h.g17.c3339 (neg2 b85) b29 b56 b34
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  exact u5x5 h.g41.c7402 (neg2 b64) b5 b33 (neg2 b82) b91

theorem d13091 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 83 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b56 : v 56 := u4x0 (d13090 v h) b71 b34 b7
  have b57 : v 57 := u4x2 h.g23.c4016 b43 (neg2 b56) (neg2 b70)
  have b82 : v 82 := u4x3 h.g28.c4755 (neg2 b56) b43 b29
  have b50 : ¬ v 50 := u4x0 (d11577 v h) (neg2 b57) b7 (neg2 b85)
  have b5 : v 5 := u4x2 h.g7.c897 (neg2 b84) b7 (neg2 b57)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b6 : v 6 := u5x1 h.g44.c7888 (neg2 b64) b34 (neg2 b83) b91
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7548 (neg2 b70) b47 (neg2 b82)
  have b90 : v 90 := u5x4 h.g48.c8365 (neg2 b57) b7 (neg2 b77) (neg2 b84)
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  exact u4x4 h.g43.c7808 (neg2 b54) b34 (neg2 b83) (neg2 b90)

theorem d13092 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 83 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : v 71 := u4x0 (d13091 v h) (neg2 b83) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b57 : v 57 := u4x2 h.g23.c4016 b43 (neg2 b56) (neg2 b70)
  have b61 : v 61 := u5x3 h.g24.c4124 (neg2 b71) b43 (neg2 b56) (neg2 b70)
  have b82 : v 82 := u4x3 h.g28.c4746 (neg2 b56) b43 (neg2 b71)
  have b63 : ¬ v 63 := u4x2 h.g23.c4019 b43 (neg2 b56) (neg2 b70)
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  have b50 : ¬ v 50 := u4x2 h.g7.c888 (neg2 b84) b7 (neg2 b57)
  have b54 : v 54 := u4x2 (d11627 v h) (neg2 b57) (neg2 b71) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b69 : v 69 := u5x4 h.g17.c3289 (neg2 b83) b34 (neg2 b54) (neg2 b61)
  have b90 : ¬ v 90 := u4x3 h.g43.c7808 (neg2 b54) b34 (neg2 b83)
  have b33 : v 33 := u4x1 h.g40.c7322 (neg2 b61) (neg2 b82) (neg2 b89)
  have b40 : v 40 := u4x1 h.g22.c3944 (neg2 b89) b63 (neg2 b69)
  have b76 : v 76 := u5x2 h.g48.c8356 (neg2 b57) b7 (neg2 b84) b90
  have b77 : ¬ v 77 := u5x2 h.g48.c8365 (neg2 b57) b7 (neg2 b84) b90
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b41 : v 41 := u4x1 h.g21.c3780 (neg2 b76) (neg2 b55) b42
  have b47 : v 47 := u5x1 h.g41.c7547 (neg2 b70) b77 (neg2 b82) (neg2 b89)
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d13093 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 83 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b56 : ¬ v 56 := u4x0 (d13092 v h) (neg2 b83) b34 b7
  have b71 : v 71 := u4x0 (d13091 v h) (neg2 b83) b34 b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b91 : ¬ v 91 := u5x0 h.g8.c1064 b7 b56 b63 (neg2 b64)
  have b5 : v 5 := u5x2 h.g7.c896 (neg2 b84) b7 (neg2 b57) (neg2 b64)
  have b85 : ¬ v 85 := u4x1 (d11563 v h) (neg2 b57) b56 b7
  have b54 : v 54 := u4x2 (d11627 v h) (neg2 b57) (neg2 b71) b7
  have b6 : v 6 := u5x1 h.g44.c7888 (neg2 b64) b34 (neg2 b83) b91
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  exact u5x5 h.g41.c7547 (neg2 b70) b47 b77 (neg2 b82) (neg2 b89)

theorem d13094 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 83 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b50 : v 50 := u4x0 (d13093 v h) (neg2 b83) b34 b7
  have b6 : v 6 := u4x3 h.g7.c891 (neg2 b84) b7 (neg2 b50)
  have b57 : ¬ v 57 := u4x3 h.g7.c888 (neg2 b84) b7 (neg2 b50)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b71 : v 71 := u4x0 (d13091 v h) (neg2 b83) b34 b7
  have b82 : v 82 := u4x1 (d11698 v h) (neg2 b50) (neg2 b71) b43
  have b35 : v 35 := u4x3 h.g15.c3051 b29 (neg2 b54) b34
  have b89 : v 89 := u4x3 h.g43.c7807 (neg2 b54) b34 (neg2 b83)
  have b33 : v 33 := u4x1 h.g38.c7106 b5 (neg2 b82) (neg2 b89)
  have b75 : ¬ v 75 := u4x1 h.g38.c7097 b5 (neg2 b82) (neg2 b89)
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  exact u5x5 h.g46.c8169 (neg2 b50) b7 b75 (neg2 b84) b49

theorem d13095 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b71 : v 71 := u4x0 (d13091 v h) (neg2 b83) b34 b7
  have b56 : ¬ v 56 := u4x0 (d13092 v h) (neg2 b83) b34 b7
  have b50 : v 50 := u4x0 (d13093 v h) (neg2 b83) b34 b7
  have b6 : v 6 := u4x3 h.g7.c891 (neg2 b84) b7 (neg2 b50)
  have b57 : ¬ v 57 := u4x3 h.g7.c888 (neg2 b84) b7 (neg2 b50)
  have b47 : v 47 := u4x1 h.g23.c4025 b43 b57 (neg2 b70)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 (d13094 v h) (neg2 b83) b34 b7
  have b63 : ¬ v 63 := u5x3 h.g24.c4118 (neg2 b71) b43 b54 (neg2 b70)
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b89 : ¬ v 89 := u4x0 h.g8.c1029 b5 b63 b7
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  exact u5x5 h.g46.c8167 (neg2 b50) b7 b75 (neg2 b84) b89

theorem d13096 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u3x0 (d13085 v h) b34 b7
  have b48 : v 48 := u3x0 (d13089 v h) b34 b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b83 : ¬ v 83 := u3x0 (d13095 v h) b34 b7
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  have b71 : v 71 := u4x1 (d13090 v h) b56 b34 b7
  exact u4x4 (d11615 v h) (neg2 b71) b61 (neg2 b50) b7

theorem d13097 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 70 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b78 : ¬ v 78 := u4x1 (d11541 v h) (neg2 b50) b43 b29
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b71 : ¬ v 71 := u4x0 (d11615 v h) b61 (neg2 b50) b7
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d13100 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 71 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : ¬ v 85 := u4x2 (d11623 v h) b83 (neg2 b57) b29
  have b78 : ¬ v 78 := u4x3 (d11582 v h) (neg2 b50) (neg2 b57) b7
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d13102 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 71 ∨ ¬ v 48 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b57 : ¬ v 57 := u5x0 (d13100 v h) b71 b83 (neg2 b50) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u5x0 (d13097 v h) (neg2 b70) b83 (neg2 b50) b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b77 : ¬ v 77 := u4x0 h.g6.c696 b7 (neg2 b50) b61
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b76 : ¬ v 76 := u5x0 h.g21.c3781 b41 b40 b61 b68
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  exact u4x4 h.g8.c1074 (neg2 b91) b7 (neg2 b50) b63

theorem d13103 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 48 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : v 61 := u6x0 (d13102 v h) b71 (neg2 b48) b83 (neg2 b50) b7
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b6 : v 6 := u4x1 h.g8.c1053 (neg2 b90) (neg2 b50) b7
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  exact u5x5 (d12058 v h) b33 b40 (neg2 b6) b85 (neg2 b48)

theorem d13104 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b43 : v 43 := u5x0 (d13097 v h) (neg2 b70) b83 (neg2 b50) b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b71 : v 71 := u5x0 (d13103 v h) (neg2 b48) b83 (neg2 b50) b7
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b6 : v 6 := u4x2 (d11701 v h) (neg2 b50) (neg2 b71) b7
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b42 : v 42 := u4x3 h.g22.c3978 (neg2 b90) b41 b40
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b63 : ¬ v 63 := u4x2 h.g23.c4082 b45 b47 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b89 : ¬ v 89 := u4x0 h.g8.c1029 b5 b63 b7
  have b78 : v 78 := u4x2 h.g45.c8067 b7 (neg2 b77) b49
  exact u4x4 (d11537 v h) b89 (neg2 b78) b29 (neg2 b50)

theorem d13105 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 40 ∨ ¬ v 61 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g22.c3947 (neg2 b89) b40 (neg2 b62)
  have b76 : v 76 := u4x2 h.g40.c7334 (neg2 b62) b40 (neg2 b89)
  have b54 : ¬ v 54 := u5x2 h.g16.c3154 (neg2 b78) b29 (neg2 b61) b69
  exact u4x4 h.g25.c4256 (neg2 b76) b48 b54 (neg2 b70)

theorem d13106 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 77 ∨ ¬ v 35 ∨ v 75 ∨ ¬ v 33 ∨ ¬ v 43 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b47 : v 47 := u7x0 (d13012 v h) b83 b48 (neg2 b70) (neg2 b35) (neg2 b43) b7
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  exact u5x5 h.g46.c8169 (neg2 b50) b7 b75 (neg2 b84) b49

theorem d13107 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 33 ∨ ¬ v 71 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b6 : v 6 := u4x2 (d11701 v h) (neg2 b50) (neg2 b71) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b78 : ¬ v 78 := u6x0 (d13105 v h) b40 (neg2 b61) b48 (neg2 b50) b7
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b70 : ¬ v 70 := u9x0 (d13106 v h) b77 (neg2 b35) b75 (neg2 b33) (neg2 b43) b83 (neg2 b50) b7
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b49 : v 49 := u5x4 h.g46.c8172 (neg2 b50) b7 b75 b42
  have b89 : v 89 := u5x4 h.g46.c8170 (neg2 b50) b7 b75 b42
  have b91 : ¬ v 91 := u5x4 h.g46.c8171 (neg2 b50) b7 b75 b42
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b62 : ¬ v 62 := u4x2 h.g22.c3946 (neg2 b89) b40 b70
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  exact u4x4 h.g31.c5077 (neg2 b68) b29 b84 b91

theorem d13108 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 71 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b6 : v 6 := u4x2 (d11701 v h) (neg2 b50) (neg2 b71) b7
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b40 : v 40 := u6x0 (d13107 v h) (neg2 b33) (neg2 b71) b83 (neg2 b50) b7
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b63 : ¬ v 63 := u6x1 (d11995 v h) b83 (neg2 b90) b41 b48 b47
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b89 : ¬ v 89 := u4x0 h.g8.c1029 b5 b63 b7
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d13109 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 63 ∨ v 42 ∨ ¬ v 91 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 35 ∨ ¬ v 47 ∨ v 85 ∨ ¬ v 61 ∨ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b32 : v 32 := u8x0 (d13013 v h) (neg2 b61) b78 (neg2 b5) b85 b76 (neg2 b47) b83
  have b49 : v 49 := u5x1 h.g49.c8522 (neg2 b63) b76 b42 (neg2 b91)
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  exact u4x4 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35) (neg2 b49)

theorem d13110 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b57 : ¬ v 57 := u4x0 (d11628 v h) (neg2 b71) b7 (neg2 b50)
  have b6 : v 6 := u4x2 (d11701 v h) (neg2 b50) (neg2 b71) b7
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b90 : v 90 := u5x4 h.g29.c4879 (neg2 b61) b29 (neg2 b71) b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b33 : ¬ v 33 := u5x0 (d13108 v h) (neg2 b71) b83 (neg2 b50) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3056 b29 b33 (neg2 b61)
  have b47 : v 47 := u4x3 h.g40.c7320 (neg2 b61) b33 b83
  have b89 : ¬ v 89 := u4x3 h.g40.c7319 (neg2 b61) b33 b83
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b82 : v 82 := u4x3 (d11731 v h) (neg2 b71) (neg2 b50) b89
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b69 : v 69 := u4x3 h.g17.c3271 (neg2 b82) b33 (neg2 b61)
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b41 : v 41 := u4x1 h.g22.c3977 (neg2 b90) b40 (neg2 b69)
  have b91 : v 91 := u5x4 h.g41.c7537 (neg2 b69) b40 b33 (neg2 b82)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b63 : v 63 := u4x3 h.g8.c1074 (neg2 b91) b7 (neg2 b50)
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b70 : ¬ v 70 := u5x0 h.g45.c8030 b48 b77 b84 (neg2 b90)
  have b76 : v 76 := u11x0 (d13109 v h) (neg2 b63) b42 (neg2 b91) (neg2 b5) b78 (neg2 b35) (neg2 b47) b85 (neg2 b61) b83
  have b56 : ¬ v 56 := u4x2 h.g25.c4264 (neg2 b76) b48 b68
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d13111 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b71 : ¬ v 71 := u4x0 (d13110 v h) b83 (neg2 b50) b7
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b40 : v 40 := u6x1 (d13105 v h) (neg2 b78) (neg2 b61) b48 (neg2 b50) b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  exact u6x6 (d10765 v h) (neg2 b61) b47 (neg2 b40) b83 (neg2 b42) b49

theorem d13112 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 40 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u4x0 (d13111 v h) b83 (neg2 b50) b7
  have b71 : ¬ v 71 := u4x0 (d13110 v h) b83 (neg2 b50) b7
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : ¬ v 85 := u4x1 (d11534 v h) (neg2 b78) (neg2 b50) b29
  have b43 : v 43 := u4x2 (d11541 v h) (neg2 b50) (neg2 b78) b29
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b75 : ¬ v 75 := u4x0 h.g24.c4242 b47 b61 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4437 b47 b48 b49
  exact u5x5 h.g46.c8166 (neg2 b50) b7 b75 b82 b49

theorem d13113 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b71 : ¬ v 71 := u4x0 (d13110 v h) b83 (neg2 b50) b7
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b78 : ¬ v 78 := u5x0 (d13112 v h) (neg2 b40) b83 (neg2 b50) b7
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b43 : v 43 := u5x1 h.g30.c4943 (neg2 b63) b29 b83 (neg2 b85)
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b33 : v 33 := u4x2 h.g40.c7377 (neg2 b63) b47 (neg2 b82)
  exact u6x6 (d12601 v h) (neg2 b34) (neg2 b40) b71 (neg2 b5) (neg2 b33) b48

theorem d13114 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x0 (d13113 v h) b83 (neg2 b50) b7
  have b61 : ¬ v 61 := u4x0 (d13111 v h) b83 (neg2 b50) b7
  have b71 : ¬ v 71 := u4x0 (d13110 v h) b83 (neg2 b50) b7
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b49 : v 49 := u4x3 h.g45.c8058 b7 b71 b78
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b43 : v 43 := u5x1 h.g30.c4943 (neg2 b63) b29 b83 (neg2 b85)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b89 : v 89 := u5x4 h.g46.c8170 (neg2 b50) b7 b75 b42
  have b5 : v 5 := u4x0 h.g38.c7091 b71 b40 (neg2 b89)
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  exact u5x5 (d9269 v h) b33 b40 (neg2 b82) b91 b62

theorem d13115 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b48 : ¬ v 48 := u4x0 (d13104 v h) b83 (neg2 b50) b7
  have b71 : ¬ v 71 := u4x0 (d13110 v h) b83 (neg2 b50) b7
  have b61 : ¬ v 61 := u4x0 (d13111 v h) b83 (neg2 b50) b7
  have b77 : ¬ v 77 := u4x0 h.g6.c696 b7 (neg2 b50) b61
  have b40 : ¬ v 40 := u4x0 (d13113 v h) b83 (neg2 b50) b7
  have b78 : v 78 := u4x0 (d13114 v h) b83 (neg2 b50) b7
  have b85 : ¬ v 85 := u4x1 (d11534 v h) (neg2 b78) (neg2 b50) b29
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  exact u4x4 h.g45.c8031 (neg2 b70) b48 b77 b84

theorem d13116 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b76 : v 76 := u4x2 h.g40.c7334 (neg2 b62) b40 (neg2 b89)
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  exact u4x4 h.g45.c8043 (neg2 b70) b48 (neg2 b76) (neg2 b83)

theorem d13117 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 89 ∨ v 40 ∨ v 48 ∨ ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u4x2 h.g40.c7334 (neg2 b62) b40 (neg2 b89)
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  exact u4x4 h.g45.c8043 (neg2 b70) b48 (neg2 b76) (neg2 b83)

theorem d13118 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 89 ∨ v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b62 : ¬ v 62 := u5x0 (d13117 v h) (neg2 b89) b40 b48 (neg2 b83)
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b78 : ¬ v 78 := u5x0 (d13116 v h) b40 b48 (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b56 : ¬ v 56 := u4x2 h.g26.c4454 (neg2 b83) b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b47 : v 47 := u4x2 h.g26.c4463 (neg2 b83) b48 (neg2 b70)
  have b49 : v 49 := u4x3 h.g45.c8067 b7 (neg2 b77) b78
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b85 : v 85 := u4x3 h.g45.c8065 b7 (neg2 b77) b78
  have b33 : v 33 := u4x1 h.g40.c7325 (neg2 b61) b40 (neg2 b89)
  have b35 : v 35 := u5x4 h.g17.c3336 (neg2 b85) b29 b56 (neg2 b61)
  exact u4x4 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35) (neg2 b49)

theorem d13119 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 62 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b57 : ¬ v 57 := u4x1 (d11577 v h) (neg2 b50) b7 (neg2 b85)
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b64 : ¬ v 64 := u4x3 (d11712 v h) (neg2 b85) b29 b84
  have b5 : v 5 := u4x1 h.g6.c840 (neg2 b82) b62 b7
  have b33 : v 33 := u4x1 h.g15.c3052 b29 b57 b64
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d13120 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u5x0 (d13116 v h) b40 b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b62 : ¬ v 62 := u5x0 (d13117 v h) (neg2 b89) b40 b48 (neg2 b83)
  have b70 : ¬ v 70 := u6x0 (d13118 v h) (neg2 b89) b40 b48 (neg2 b50) b7
  have b41 : v 41 := u4x2 h.g22.c3949 (neg2 b89) b40 b70
  have b85 : ¬ v 85 := u4x0 (d13119 v h) b62 (neg2 b50) b7
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b33 : v 33 := u4x1 h.g40.c7325 (neg2 b61) b40 (neg2 b89)
  have b47 : v 47 := u4x2 h.g26.c4462 (neg2 b83) b48 b69
  have b55 : v 55 := u5x2 h.g26.c4438 (neg2 b83) b48 b62 b69
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  exact u4x4 h.g47.c8307 (neg2 b55) b42 b75 b49

theorem d13121 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 77 ∨ ¬ v 35 ∨ v 89 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b42 : v 42 := u5x3 h.g46.c8170 (neg2 b50) b7 b75 b89
  have b84 : ¬ v 84 := u5x3 h.g46.c8167 (neg2 b50) b7 b75 b89
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b69 : ¬ v 69 := u5x0 h.g45.c8004 b41 b77 b84 b48
  exact u4x4 h.g26.c4444 (neg2 b83) b48 b55 b69

theorem d13122 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 5 ∨ v 57 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d13123 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 19 ∨ v 20 ∨ ¬ v 47 ∨ v 48 ∨ ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x3 h.g26.c4446 (neg2 b83) b48 b55
  have b21 : v 21 := u4x3 h.g11.c2151 (neg2 b83) b20 b55
  exact u4x4 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b21) (neg2 b49)

theorem d13124 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u5x0 (d13120 v h) b40 b48 (neg2 b50) b7
  have b82 : v 82 := u4x2 (d11716 v h) b89 (neg2 b50) b29
  have b78 : ¬ v 78 := u5x0 (d13116 v h) b40 b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b57 : ¬ v 57 := u4x0 (d11628 v h) (neg2 b71) b7 (neg2 b50)
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b75 : v 75 := u7x0 (d13121 v h) b77 (neg2 b35) b89 b48 (neg2 b50) b7
  have b5 : v 5 := u4x0 h.g38.c7093 (neg2 b75) b78 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b64 : v 64 := u4x3 h.g15.c3055 b29 b33 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3056 b29 b33 (neg2 b61)
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b47 : v 47 := u4x3 h.g40.c7323 (neg2 b61) b33 (neg2 b82)
  have b69 : v 69 := u4x3 h.g17.c3271 (neg2 b82) b33 (neg2 b61)
  have b62 : ¬ v 62 := u4x2 h.g21.c3757 (neg2 b75) b40 b68
  have b41 : v 41 := u4x2 h.g21.c3760 (neg2 b75) b40 b68
  have b91 : v 91 := u5x4 h.g41.c7537 (neg2 b69) b40 b33 (neg2 b82)
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b63 : v 63 := u4x3 h.g8.c1074 (neg2 b91) b7 (neg2 b50)
  have b43 : v 43 := u4x3 (d11548 v h) (neg2 b64) b84 b29
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b73 : v 73 := u4x1 h.g42.c7629 b20 (neg2 b83) b48
  have b19 : v 19 := u4x2 h.g12.c2356 (neg2 b90) b20 b70
  have b56 : v 56 := u4x2 h.g12.c2338 (neg2 b90) b20 b70
  have b45 : v 45 := u5x1 h.g24.c4180 (neg2 b73) (neg2 b56) (neg2 b63) b68
  have b55 : v 55 := u6x0 (d13123 v h) (neg2 b19) b20 (neg2 b47) b48 (neg2 b83)
  have b38 : v 38 := u4x1 h.g33.c6019 (neg2 b55) (neg2 b73) b89
  exact u4x4 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38) (neg2 b45)

theorem d13125 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 85 ∨ v 89 ∨ v 40 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u4x1 (d13119 v h) (neg2 b85) (neg2 b50) b7
  have b57 : ¬ v 57 := u4x1 (d11577 v h) (neg2 b50) b7 (neg2 b85)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3053 b29 b33 b57
  have b84 : v 84 := u4x2 (d11712 v h) (neg2 b85) b29 (neg2 b64)
  have b75 : ¬ v 75 := u4x0 h.g21.c3757 b40 (neg2 b62) b68
  exact u5x5 h.g46.c8167 (neg2 b50) b7 b75 (neg2 b84) b89

theorem d13126 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 75 ∨ v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : v 85 := u5x0 (d13124 v h) b40 b48 (neg2 b50) b7
  have b62 : v 62 := u4x1 (d13119 v h) (neg2 b85) (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u5x0 (d13120 v h) b40 b48 (neg2 b50) b7
  have b84 : ¬ v 84 := u5x3 h.g46.c8167 (neg2 b50) b7 b75 b89
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b57 : ¬ v 57 := u4x1 (d11577 v h) (neg2 b50) b7 (neg2 b85)
  have b64 : ¬ v 64 := u4x3 (d11712 v h) (neg2 b85) b29 b84
  have b54 : ¬ v 54 := u4x1 h.g15.c3043 b29 b57 b64
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b47 : v 47 := u4x3 h.g40.c7335 (neg2 b62) b40 b76
  have b33 : v 33 := u6x0 (d13125 v h) (neg2 b85) b89 b40 (neg2 b50) b7
  have b78 : ¬ v 78 := u5x0 (d13116 v h) b40 b48 (neg2 b50) b7
  have b77 : v 77 := u7x1 (d13121 v h) b75 (neg2 b35) b89 b48 (neg2 b50) b7
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  exact u4x4 h.g45.c8067 b7 (neg2 b77) b78 b49

theorem d13127 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b89 : ¬ v 89 := u5x0 (d13120 v h) b40 b48 (neg2 b50) b7
  have b85 : v 85 := u5x0 (d13124 v h) b40 b48 (neg2 b50) b7
  have b33 : v 33 := u6x0 (d13125 v h) (neg2 b85) b89 b40 (neg2 b50) b7
  have b62 : v 62 := u4x1 (d13119 v h) (neg2 b85) (neg2 b50) b7
  have b57 : ¬ v 57 := u4x1 (d11577 v h) (neg2 b50) b7 (neg2 b85)
  have b78 : ¬ v 78 := u5x0 (d13116 v h) b40 b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b56 : ¬ v 56 := u5x0 h.g44.c7843 b48 b75 (neg2 b83) b89
  have b42 : v 42 := u5x3 h.g46.c8170 (neg2 b50) b7 b75 b89
  have b84 : ¬ v 84 := u5x3 h.g46.c8167 (neg2 b50) b7 b75 b89
  have b64 : ¬ v 64 := u4x3 (d11712 v h) (neg2 b85) b29 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5078 b29 b84 (neg2 b85)
  have b54 : ¬ v 54 := u4x1 h.g15.c3043 b29 b57 b64
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b90 : v 90 := u4x3 h.g40.c7333 (neg2 b62) b40 b76
  have b35 : ¬ v 35 := u6x0 (d13126 v h) b75 b40 b48 (neg2 b50) b7
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 h.g31.c5133 b43 b29 b84
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  have b13 : v 13 := u4x1 h.g10.c1690 (neg2 b90) b56 b70
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  have b12 : ¬ v 12 := u4x0 h.g1.c187 (neg2 b33) (neg2 b13) (neg2 b34)
  have b8 : ¬ v 8 := u4x0 h.g1.c194 (neg2 b36) (neg2 b13) (neg2 b41)
  exact u4x4 h.g8.c1110 b8 b12 b57 b14

theorem d13128 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : ¬ v 89 := u5x0 (d13120 v h) b40 b48 (neg2 b50) b7
  have b85 : v 85 := u5x0 (d13124 v h) b40 b48 (neg2 b50) b7
  have b62 : v 62 := u4x1 (d13119 v h) (neg2 b85) (neg2 b50) b7
  have b33 : v 33 := u6x0 (d13125 v h) (neg2 b85) b89 b40 (neg2 b50) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b75 : v 75 := u5x0 (d13127 v h) b40 b48 (neg2 b50) b7
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b68 : v 68 := u4x3 h.g21.c3757 (neg2 b75) b40 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g21.c3758 (neg2 b75) b40 (neg2 b62)
  have b56 : v 56 := u5x2 h.g17.c3335 (neg2 b85) b29 (neg2 b61) (neg2 b68)
  exact u4x4 h.g26.c4453 (neg2 b83) b48 (neg2 b56) b69

theorem d13129 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 75 ∨ ¬ v 33 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b85 : v 85 := u4x3 h.g38.c7093 b5 (neg2 b75) b78
  have b47 : v 47 := u4x3 h.g38.c7095 b5 (neg2 b75) b78
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b56 : v 56 := u5x2 h.g17.c3334 (neg2 b85) b29 (neg2 b61) b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3343 (neg2 b85) b29 (neg2 b61) b70
  have b42 : ¬ v 42 := u5x4 (d12881 v h) (neg2 b47) (neg2 b56) (neg2 b40) b48
  have b69 : v 69 := u5x4 h.g26.c4450 (neg2 b83) b48 (neg2 b56) (neg2 b63)
  exact u5x5 (d12381 v h) b41 b54 (neg2 b69) b48 b42

theorem d13130 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 33 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : v 61 := u4x2 h.g5.c651 (neg2 b75) b5 b7
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b78 : v 78 := u6x0 (d13129 v h) (neg2 b75) (neg2 b33) b48 (neg2 b50) b7
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b43 : v 43 := u4x2 (d11541 v h) (neg2 b50) (neg2 b78) b29
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  have b68 : v 68 := u4x3 h.g24.c4243 (neg2 b75) b47 (neg2 b63)
  exact u5x5 h.g16.c3146 (neg2 b78) b29 b55 (neg2 b61) (neg2 b68)

theorem d13131 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b75 : ¬ v 75 := u5x0 (d13130 v h) (neg2 b33) b48 (neg2 b50) b7
  have b56 : ¬ v 56 := u4x0 h.g44.c7845 b48 b75 (neg2 b83)
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b70 : ¬ v 70 := u4x3 h.g26.c4445 (neg2 b83) b48 b55
  have b69 : v 69 := u4x3 h.g26.c4444 (neg2 b83) b48 b55
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b61 : v 61 := u4x3 h.g6.c696 (neg2 b77) b7 (neg2 b50)
  have b85 : ¬ v 85 := u5x0 h.g17.c3334 b29 b56 (neg2 b61) b70
  have b78 : ¬ v 78 := u5x3 h.g29.c4873 (neg2 b61) b29 b76 b90
  exact u4x4 h.g45.c8065 b7 (neg2 b77) b78 b85

theorem d13132 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 78 ∨ ¬ v 61 ∨ v 75 ∨ v 33 ∨ v 48 ∨ ¬ v 83 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b69 : v 69 := u4x3 h.g26.c4444 (neg2 b83) b48 b55
  have b85 : ¬ v 85 := u5x0 h.g18.c3352 b29 b33 (neg2 b61) b70
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  exact u4x4 h.g45.c8065 b7 (neg2 b77) b78 b85

theorem d13133 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 61 ∨ v 75 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x0 (d13131 v h) b48 (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3057 b29 b33 (neg2 b61)
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b41 : v 41 := u8x0 (d13132 v h) b78 (neg2 b61) b75 b33 b48 (neg2 b83) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  exact u5x5 h.g46.c8170 (neg2 b50) b7 b75 b42 b89

theorem d13134 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 75 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x0 (d13131 v h) b48 (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3055 b29 b33 (neg2 b61)
  have b78 : v 78 := u6x0 (d13133 v h) (neg2 b61) b75 b48 (neg2 b50) b7
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  have b82 : ¬ v 82 := u4x2 h.g40.c7322 (neg2 b61) b33 (neg2 b89)
  exact u5x5 h.g46.c8165 (neg2 b50) b7 b75 b82 (neg2 b91)

theorem d13135 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 71 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : ¬ v 85 := u4x1 (d11534 v h) (neg2 b78) (neg2 b50) b29
  have b43 : v 43 := u4x2 (d11541 v h) (neg2 b50) (neg2 b78) b29
  have b42 : v 42 := u4x2 h.g45.c8062 b7 b71 b85
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  exact u4x4 h.g26.c4464 (neg2 b83) b48 b47 b49

theorem d13136 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b33 : ¬ v 33 := u4x0 (d13131 v h) b48 (neg2 b50) b7
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b61 : ¬ v 61 := u5x0 (d13134 v h) b75 b48 (neg2 b50) b7
  have b77 : ¬ v 77 := u4x0 h.g6.c696 b7 (neg2 b50) b61
  have b71 : ¬ v 71 := u4x0 (d11615 v h) b61 (neg2 b50) b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b78 : ¬ v 78 := u5x0 (d13135 v h) b71 b48 (neg2 b50) b7
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b57 : ¬ v 57 := u4x1 (d11577 v h) (neg2 b50) b7 (neg2 b85)
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b5 : v 5 := u5x1 h.g41.c7402 (neg2 b64) b33 (neg2 b82) b91
  have b47 : v 47 := u6x4 (d11024 v h) b33 (neg2 b82) b29 (neg2 b85) b70
  have b89 : v 89 := u7x3 (d13121 v h) b75 b77 (neg2 b35) b48 (neg2 b50) b7
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b19 : v 19 := u4x0 h.g39.c7160 b33 (neg2 b82) (neg2 b89)
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  exact u6x6 (d13123 v h) b55 (neg2 b19) b20 (neg2 b47) b48 (neg2 b83)

theorem d13137 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : v 75 := u4x0 (d13136 v h) b48 (neg2 b50) b7
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b77 : ¬ v 77 := u4x0 h.g6.c696 b7 (neg2 b50) b61
  have b71 : ¬ v 71 := u4x0 (d11615 v h) b61 (neg2 b50) b7
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b78 : ¬ v 78 := u5x0 (d13135 v h) b71 b48 (neg2 b50) b7
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b49 : v 49 := u4x3 h.g45.c8058 b7 b71 b78
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b62 : v 62 := u4x1 (d13119 v h) (neg2 b85) (neg2 b50) b7
  have b47 : v 47 := u4x2 h.g26.c4462 (neg2 b83) b48 b69
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b56 : ¬ v 56 := u4x2 h.g26.c4453 (neg2 b83) b48 b69
  have b90 : ¬ v 90 := u5x0 h.g22.c3955 b41 b56 (neg2 b62) b70
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b76 : ¬ v 76 := u5x0 h.g21.c3774 b41 (neg2 b55) b61 b42
  exact u4x4 h.g48.c8494 (neg2 b62) b42 b76 b90

theorem d13138 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b40 : v 40 := u4x0 (d13128 v h) b48 (neg2 b50) b7
  have b33 : ¬ v 33 := u4x0 (d13131 v h) b48 (neg2 b50) b7
  have b75 : v 75 := u4x0 (d13136 v h) b48 (neg2 b50) b7
  have b61 : v 61 := u4x0 (d13137 v h) b48 (neg2 b50) b7
  have b64 : v 64 := u4x3 h.g15.c3055 b29 b33 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3056 b29 b33 (neg2 b61)
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b78 : ¬ v 78 := u4x1 (d11541 v h) (neg2 b50) b43 b29
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b84 : v 84 := u4x1 (d11548 v h) (neg2 b64) b29 b43
  have b89 : ¬ v 89 := u4x3 h.g40.c7322 (neg2 b61) b33 (neg2 b82)
  have b69 : v 69 := u4x3 h.g17.c3271 (neg2 b82) b33 (neg2 b61)
  have b77 : ¬ v 77 := u5x2 h.g47.c8176 (neg2 b50) b7 (neg2 b84) b89
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b85 : ¬ v 85 := u5x0 h.g18.c3352 b29 b33 (neg2 b61) b70
  exact u4x4 h.g38.c7102 b5 b33 b78 b85

theorem d13139 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 78 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b48 : v 48 := u3x0 (d13138 v h) (neg2 b50) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  exact u4x4 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34) (neg2 b48)

theorem d13140 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 61 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b48 : v 48 := u3x0 (d13138 v h) (neg2 b50) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b47 : v 47 := u4x1 h.g26.c4433 (neg2 b82) (neg2 b63) (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  exact u6x6 (d13125 v h) b33 (neg2 b85) b89 b40 (neg2 b50) b7

theorem d13141 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b48 : v 48 := u3x0 (d13138 v h) (neg2 b50) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b78 : v 78 := u4x1 (d13139 v h) b85 (neg2 b50) b7
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b43 : v 43 := u4x2 (d11541 v h) (neg2 b50) (neg2 b78) b29
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b45 : ¬ v 45 := u7x0 (d10431 v h) (neg2 b34) (neg2 b6) b85 (neg2 b43) (neg2 b36) (neg2 b48)
  exact u4x4 h.g23.c4082 b45 b47 (neg2 b63) (neg2 b70)

theorem d13142 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b83 : v 83 := u3x0 (d13115 v h) (neg2 b50) b7
  have b6 : v 6 := u4x1 h.g7.c864 (neg2 b83) (neg2 b50) b7
  have b48 : v 48 := u3x0 (d13138 v h) (neg2 b50) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u3x0 (d13141 v h) (neg2 b50) b7
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b82 : v 82 := u4x2 (d11717 v h) (neg2 b85) b29 (neg2 b50)
  have b61 : ¬ v 61 := u4x1 (d13140 v h) (neg2 b85) (neg2 b50) b7
  have b47 : v 47 := u4x1 h.g26.c4433 (neg2 b82) (neg2 b63) (neg2 b70)
  have b71 : ¬ v 71 := u4x0 (d11615 v h) b61 (neg2 b50) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  exact u6x6 (d13125 v h) b33 (neg2 b85) b89 b40 (neg2 b50) b7

theorem d13143 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 61 ∨ ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b57 : ¬ v 57 := u4x0 (d11651 v h) b5 b7 (neg2 b85)
  have b71 : ¬ v 71 := u4x0 (d11614 v h) b61 b5 b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b78 : ¬ v 78 := u4x1 (d11713 v h) (neg2 b64) (neg2 b85) b29
  exact u4x4 h.g45.c8058 b7 b71 b78 b49

theorem d13144 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 89 ∨ ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b43 : v 43 := u4x0 h.g23.c4010 b50 (neg2 b63) (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4073 (neg2 b56) (neg2 b63) (neg2 b70)
  have b46 : v 46 := u4x0 h.g23.c4100 (neg2 b56) (neg2 b63) (neg2 b70)
  have b38 : ¬ v 38 := u4x2 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b45)
  have b31 : ¬ v 31 := u4x0 h.g3.c413 (neg2 b45) (neg2 b34) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g33.c6001 b31 b38 b89
  have b55 : ¬ v 55 := u4x0 h.g33.c6028 b38 b31 b89
  have b73 : ¬ v 73 := u5x0 h.g5.c585 b3 b54 b6 b7
  have b80 : ¬ v 80 := u5x0 h.g6.c774 b3 b55 b6 b7
  have b52 : v 52 := u4x1 h.g4.c477 b3 b6 b7
  have b18 : v 18 := u5x1 h.g35.c6595 (neg2 b52) b32 b39 b89
  have b15 : v 15 := u4x0 h.g27.c4520 b73 b80 (neg2 b85)
  exact u4x4 h.g2.c297 (neg2 b15) (neg2 b43) (neg2 b18) (neg2 b46)

theorem d13145 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 61 ∨ ¬ v 47 ∨ ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b5 : v 5 := u5x0 (d13143 v h) b61 (neg2 b85) (neg2 b48) b7
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b63 : ¬ v 63 := u7x0 (d13144 v h) b89 (neg2 b5) (neg2 b47) (neg2 b85) (neg2 b48) b7
  have b35 : v 35 := u5x4 h.g18.c3351 (neg2 b85) b29 b33 b63
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b77 : ¬ v 77 := u5x0 h.g25.c4285 b49 (neg2 b56) b61 b68
  have b84 : ¬ v 84 := u4x3 h.g47.c8331 (neg2 b56) b49 b75
  have b42 : v 42 := u5x3 h.g47.c8332 (neg2 b56) b49 b75 b89
  have b64 : ¬ v 64 := u4x3 (d11712 v h) (neg2 b85) b29 b84
  have b43 : v 43 := u4x1 h.g31.c5133 (neg2 b70) b29 b84
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  exact u4x4 h.g7.c853 (neg2 b83) b6 b55 b69

theorem d13146 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 47 ∨ ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b5 : v 5 := u5x0 (d13143 v h) b61 (neg2 b85) (neg2 b48) b7
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b89 : v 89 := u6x0 (d13145 v h) b61 (neg2 b47) (neg2 b85) (neg2 b48) b7
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b43 : v 43 := u4x1 h.g28.c4755 (neg2 b56) b29 b82
  have b49 : v 49 := u4x1 h.g47.c8328 (neg2 b56) b75 b82
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b42 : ¬ v 42 := u4x2 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b49)
  exact u4x4 h.g22.c3951 (neg2 b89) b40 b41 b42

theorem d13147 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b61 : v 61 := u5x0 (d13146 v h) (neg2 b47) (neg2 b85) (neg2 b48) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b78 : ¬ v 78 := u4x2 h.g29.c4892 (neg2 b61) b29 (neg2 b85)
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  have b84 : v 84 := u4x2 (d11712 v h) (neg2 b85) b29 (neg2 b64)
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b6 : v 6 := u5x1 h.g44.c7871 (neg2 b64) b77 (neg2 b83) (neg2 b90)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b43 : v 43 := u4x0 h.g23.c4010 b50 (neg2 b63) (neg2 b70)
  have b76 : v 76 := u4x2 h.g49.c8520 (neg2 b63) b49 (neg2 b84)
  have b55 : v 55 := u5x2 h.g26.c4469 (neg2 b84) b49 (neg2 b63) (neg2 b70)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  exact u4x4 h.g44.c7829 (neg2 b55) b41 (neg2 b76) (neg2 b90)

theorem d13148 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b47 : ¬ v 47 := u4x0 (d13147 v h) (neg2 b85) (neg2 b48) b7
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b78 : ¬ v 78 := u4x2 h.g29.c4892 (neg2 b61) b29 (neg2 b85)
  have b49 : ¬ v 49 := u4x3 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b35)
  exact u4x4 h.g45.c8067 b7 (neg2 b77) b78 b49

theorem d13149 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b47 : ¬ v 47 := u4x0 (d13147 v h) (neg2 b85) (neg2 b48) b7
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b61 : ¬ v 61 := u4x0 (d13148 v h) (neg2 b85) (neg2 b48) b7
  have b49 : v 49 := u4x1 h.g25.c4296 (neg2 b77) b47 b61
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  exact u6x6 (d11335 v h) (neg2 b54) b29 b47 (neg2 b85) b35 (neg2 b70)

theorem d13150 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b42 : v 42 := u4x2 h.g46.c8080 b7 b35 b85
  have b43 : v 43 := u4x1 h.g31.c5136 (neg2 b70) b29 (neg2 b78)
  exact u4x4 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42) (neg2 b49)

theorem d13151 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 61 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u3x0 (d13150 v h) (neg2 b48) b7
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b90 : v 90 := u4x2 (d11718 v h) (neg2 b57) (neg2 b78) b29
  have b43 : v 43 := u4x1 h.g31.c5136 (neg2 b70) b29 (neg2 b78)
  have b5 : v 5 := u4x2 (d11652 v h) (neg2 b57) (neg2 b78) b7
  have b55 : v 55 := u4x2 (d11581 v h) (neg2 b78) (neg2 b57) b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b75 : v 75 := u4x2 h.g44.c7820 (neg2 b55) b41 (neg2 b90)
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b47 : v 47 := u4x1 h.g24.c4241 (neg2 b75) b61 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b89 : ¬ v 89 := u5x4 h.g41.c7505 (neg2 b68) b33 (neg2 b75) b40
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b54 : ¬ v 54 := u5x0 h.g28.c4693 b29 (neg2 b71) (neg2 b78) b89
  exact u4x4 (d11613 v h) b61 (neg2 b71) b7 b54

theorem d13152 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 78 ∨ v 61 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5136 (neg2 b70) b29 (neg2 b78)
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u5x2 (d12058 v h) b33 b40 b85 (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b89 : v 89 := u4x3 h.g28.c4702 (neg2 b54) b29 (neg2 b78)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  exact u5x5 h.g16.c3160 (neg2 b78) b29 b33 b62 b69

theorem d13153 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 61 ∨ v 49 ∨ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  exact u4x4 h.g25.c4296 (neg2 b77) b49 b47 b61

theorem d13154 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 43 ∨ v 41 ∨ ¬ v 54 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 35 ∨ v 61 ∨ v 40 ∨ ¬ v 48 ∨ v 50 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b42 : v 42 := u4x3 h.g22.c3951 (neg2 b89) b40 b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b38 : ¬ v 38 := u7x0 (d12999 v h) b75 (neg2 b54) b82 (neg2 b42) (neg2 b35) (neg2 b43)
  have b66 : ¬ v 66 := u4x3 h.g10.c1745 b15 b50 b20
  exact u4x4 h.g20.c3598 b38 b40 b41 b66

theorem d13155 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 41 ∨ v 61 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b35 : v 35 := u4x0 (d13151 v h) b61 (neg2 b48) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u3x0 (d13150 v h) (neg2 b48) b7
  have b47 : v 47 := u5x0 (d13153 v h) b61 b49 b40 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b78 : ¬ v 78 := u5x1 (d13152 v h) b33 b61 (neg2 b48) b7
  have b6 : ¬ v 6 := u5x2 (d12058 v h) b33 b40 b85 (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7570 b6 b78 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : v 43 := u9x0 (d10203 v h) b29 b40 b50 b6 (neg2 b48) b41 b7 (neg2 b70)
  have b89 : ¬ v 89 := u11x0 (d13154 v h) (neg2 b43) b41 (neg2 b54) b33 (neg2 b47) (neg2 b35) b61 b40 (neg2 b48) b50
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b84 : ¬ v 84 := u5x3 h.g48.c8358 (neg2 b57) b7 b76 b49
  have b83 : v 83 := u5x3 h.g48.c8355 (neg2 b57) b7 b76 b49
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b39 : ¬ v 39 := u4x2 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b46)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  exact u4x4 h.g36.c6676 (neg2 b55) b39 b32 b89

theorem d13156 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 61 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b49 : ¬ v 49 := u3x0 (d13150 v h) (neg2 b48) b7
  have b47 : v 47 := u5x0 (d13153 v h) b61 b49 b40 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b78 : ¬ v 78 := u5x1 (d13152 v h) b33 b61 (neg2 b48) b7
  have b6 : ¬ v 6 := u5x2 (d12058 v h) b33 b40 b85 (neg2 b48)
  have b71 : v 71 := u4x1 h.g42.c7570 b6 b78 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b35 : v 35 := u4x0 (d13151 v h) b61 (neg2 b48) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : v 43 := u9x0 (d10203 v h) b29 b40 b50 b6 (neg2 b48) b41 b7 (neg2 b70)
  have b89 : ¬ v 89 := u11x0 (d13154 v h) (neg2 b43) b41 (neg2 b54) b33 (neg2 b47) (neg2 b35) b61 b40 (neg2 b48) b50
  have b82 : v 82 := u5x3 h.g28.c4690 (neg2 b54) b29 (neg2 b71) b89
  have b57 : ¬ v 57 := u5x0 (d13155 v h) b41 b61 (neg2 b48) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b90 : ¬ v 90 := u5x4 h.g44.c7874 (neg2 b64) b6 b77 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7819 b41 b75 b89
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b69 : v 69 := u5x4 h.g16.c3250 (neg2 b82) b33 b55 b62
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b39 : v 39 := u4x0 h.g20.c3626 b40 b41 (neg2 b69)
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d13157 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u3x0 (d13150 v h) (neg2 b48) b7
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b35 : v 35 := u4x0 (d13151 v h) b61 (neg2 b48) b7
  have b47 : v 47 := u5x0 (d13153 v h) b61 b49 b40 (neg2 b70)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u5x2 (d12058 v h) b33 b40 b85 (neg2 b48)
  have b78 : ¬ v 78 := u5x1 (d13152 v h) b33 b61 (neg2 b48) b7
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b41 : v 41 := u4x0 (d13156 v h) b61 (neg2 b48) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  exact u5x5 h.g48.c8361 (neg2 b57) b7 b76 b42 b49

theorem d13158 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b61 : v 61 := u3x0 (d13157 v h) (neg2 b48) b7
  have b49 : ¬ v 49 := u3x0 (d13150 v h) (neg2 b48) b7
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b76 : ¬ v 76 := u4x1 h.g42.c7582 b6 (neg2 b83) b85
  exact u5x5 h.g48.c8358 (neg2 b57) b7 b76 (neg2 b84) b49

theorem d13160 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 76 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b61 : v 61 := u3x0 (d13157 v h) (neg2 b48) b7
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b33 : v 33 := u5x1 h.g40.c7306 (neg2 b61) b76 b40 b90
  have b78 : ¬ v 78 := u5x3 h.g29.c4873 (neg2 b61) b29 b76 b90
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  exact u4x4 h.g41.c7551 (neg2 b70) b47 b77 b40

theorem d13161 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b61 : v 61 := u3x0 (d13157 v h) (neg2 b48) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b43 : v 43 := u4x0 (d13158 v h) b6 (neg2 b48) b7
  have b41 : ¬ v 41 := u4x2 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b48)
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b90 : v 90 := u4x0 (d13160 v h) b76 (neg2 b48) b7
  have b69 : ¬ v 69 := u4x3 h.g22.c3977 (neg2 b90) b41 b40
  have b77 : v 77 := u5x2 h.g44.c7874 (neg2 b64) b6 b41 (neg2 b90)
  have b55 : ¬ v 55 := u4x0 h.g44.c7820 b41 b75 (neg2 b90)
  have b78 : ¬ v 78 := u5x0 h.g16.c3145 b29 b55 (neg2 b61) b69
  exact u4x4 h.g45.c8065 b7 (neg2 b77) b78 b85

theorem d13162 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b85 : ¬ v 85 := u3x0 (d13149 v h) (neg2 b48) b7
  have b49 : ¬ v 49 := u3x0 (d13150 v h) (neg2 b48) b7
  have b61 : v 61 := u3x0 (d13157 v h) (neg2 b48) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b6 : v 6 := u3x0 (d13161 v h) (neg2 b48) b7
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  exact u4x4 h.g8.c1083 (neg2 b91) b7 b5 b63

theorem d13163 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 90 ∨ v 40 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  exact u7x7 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7 (neg2 b70)

theorem d13164 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 40 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b43 : v 43 := u4x3 h.g29.c4893 (neg2 b61) b29 (neg2 b78)
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  have b41 : v 41 := u5x0 (d13163 v h) (neg2 b90) b40 (neg2 b61) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b75 : v 75 := u4x2 h.g47.c8306 (neg2 b55) b42 (neg2 b91)
  have b47 : v 47 := u5x4 (d10720 v h) b40 (neg2 b78) b33 b29
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b54 : ¬ v 54 := u5x0 h.g28.c4693 b29 (neg2 b71) (neg2 b78) b89
  have b57 : ¬ v 57 := u4x0 (d11645 v h) (neg2 b71) b68 b54
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b19 : v 19 := u5x1 h.g10.c1933 (neg2 b75) b54 b20 b68
  have b15 : v 15 := u5x1 h.g10.c1825 (neg2 b71) b54 b20 b68
  exact u4x4 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b19) (neg2 b47)

theorem d13165 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 75 ∨ ¬ v 63 ∨ ¬ v 91 ∨ v 89 ∨ ¬ v 5 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 90 ∨ ¬ v 41 ∨ v 78 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b32 : v 32 := u7x0 (d12775 v h) b78 b85 (neg2 b6) b89 (neg2 b41) (neg2 b55)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b46 : v 46 := u5x4 h.g37.c6903 (neg2 b64) b4 b77 b39
  have b60 : v 60 := u4x2 h.g20.c3612 b39 (neg2 b55) b42
  have b49 : ¬ v 49 := u4x3 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35)
  have b26 : v 26 := u4x1 h.g13.c2596 (neg2 b75) (neg2 b60) b68
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b76 : v 76 := u5x2 h.g49.c8522 (neg2 b63) b49 b42 (neg2 b91)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b56 : ¬ v 56 := u5x2 h.g25.c4263 (neg2 b76) b48 (neg2 b63) b49
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b70 : v 70 := u4x3 h.g15.c2986 (neg2 b90) b27 b56
  have b82 : v 82 := u5x3 h.g28.c4690 (neg2 b54) b29 (neg2 b71) b89
  have b84 : v 84 := u4x3 h.g45.c8040 (neg2 b70) b48 (neg2 b76)
  exact u19x19 (d13023 v h) b33 (neg2 b82) (neg2 b76) b68 b85 (neg2 b90) (neg2 b75) b42 (neg2 b55) (neg2 b71) b77 b56 (neg2 b47) (neg2 b84) (neg2 b41) b48 (neg2 b70) (neg2 b43) b7

theorem d13166 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 70 ∨ ¬ v 91 ∨ ¬ v 5 ∨ ¬ v 90 ∨ ¬ v 41 ∨ ¬ v 6 ∨ ¬ v 35 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  exact u7x7 (d13122 v h) (neg2 b20) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)

theorem d13167 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 63 ∨ v 62 ∨ ¬ v 91 ∨ v 89 ∨ ¬ v 5 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 90 ∨ ¬ v 41 ∨ v 78 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b55 : ¬ v 55 := u15x0 (d13165 v h) (neg2 b75) (neg2 b63) (neg2 b91) b89 (neg2 b5) b33 (neg2 b47) (neg2 b90) (neg2 b41) b78 b85 (neg2 b6) (neg2 b61) b7
  have b84 : ¬ v 84 := u5x0 h.g7.c875 b7 b55 b62 (neg2 b64)
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b56 : v 56 := u9x0 (d13166 v h) b70 (neg2 b91) (neg2 b5) (neg2 b90) (neg2 b41) (neg2 b6) (neg2 b35) b7
  have b76 : ¬ v 76 := u5x0 h.g25.c4261 b48 (neg2 b56) (neg2 b63) b68
  have b57 : ¬ v 57 := u5x0 h.g48.c8360 b7 b76 b42 (neg2 b91)
  have b83 : v 83 := u11x10 (d13109 v h) b76 (neg2 b63) b42 (neg2 b91) (neg2 b5) b78 (neg2 b35) (neg2 b47) b85 (neg2 b61)
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b19 : v 19 := u4x1 h.g11.c1951 (neg2 b75) b20 b68
  exact u6x6 (d13123 v h) b55 (neg2 b19) b20 (neg2 b47) b48 (neg2 b83)

theorem d13168 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 33 ∨ ¬ v 47 ∨ ¬ v 90 ∨ ¬ v 41 ∨ v 40 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b78 : ¬ v 78 := u6x0 (d13164 v h) b40 b85 (neg2 b6) (neg2 b61) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b75 : ¬ v 75 := u15x0 (d13167 v h) (neg2 b63) b62 (neg2 b91) b89 (neg2 b5) b33 (neg2 b47) (neg2 b90) (neg2 b41) b78 b85 (neg2 b6) (neg2 b61) b7
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b84 : ¬ v 84 := u5x0 h.g7.c875 b7 b55 b62 (neg2 b64)
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b56 : v 56 := u9x0 (d13166 v h) b70 (neg2 b91) (neg2 b5) (neg2 b90) (neg2 b41) (neg2 b6) (neg2 b35) b7
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b76 : ¬ v 76 := u5x0 h.g25.c4261 b48 (neg2 b56) (neg2 b63) b68
  exact u11x11 (d13109 v h) b76 (neg2 b63) b42 (neg2 b91) (neg2 b5) b78 (neg2 b35) (neg2 b47) b85 (neg2 b61) b83

theorem d13169 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 47 ∨ ¬ v 90 ∨ ¬ v 41 ∨ v 40 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b78 : ¬ v 78 := u6x0 (d13164 v h) b40 b85 (neg2 b6) (neg2 b61) b7
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b91 : ¬ v 91 := u10x0 (d13168 v h) b33 (neg2 b47) (neg2 b90) (neg2 b41) b40 b85 (neg2 b6) (neg2 b61) b7
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b84 : v 84 := u4x3 (d11710 v h) b91 (neg2 b64) b29
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b54 : ¬ v 54 := u4x0 h.g28.c4699 b29 b82 b89
  have b57 : ¬ v 57 := u4x0 (d11645 v h) (neg2 b71) b68 b54
  have b43 : v 43 := u5x1 h.g24.c4120 (neg2 b71) b54 b48 b68
  have b20 : ¬ v 20 := u7x0 (d13122 v h) (neg2 b41) (neg2 b5) b57 (neg2 b35) (neg2 b6) (neg2 b34)
  have b15 : v 15 := u5x1 h.g10.c1825 (neg2 b71) b54 b20 b68
  have b19 : ¬ v 19 := u4x2 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b47)
  have b75 : ¬ v 75 := u4x0 h.g11.c1951 b19 b20 b68
  have b21 : v 21 := u4x3 h.g12.c2358 (neg2 b90) b20 b19
  have b70 : v 70 := u4x3 h.g12.c2356 (neg2 b90) b20 b19
  have b55 : ¬ v 55 := u5x0 h.g47.c8302 b42 b75 (neg2 b84) b89
  have b49 : ¬ v 49 := u4x3 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21)
  exact u5x5 h.g26.c4472 (neg2 b84) b49 b55 b48 (neg2 b70)

theorem d13170 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 90 ∨ ¬ v 41 ∨ v 40 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b78 : ¬ v 78 := u6x0 (d13164 v h) b40 b85 (neg2 b6) (neg2 b61) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b33 : v 33 := u9x0 (d13169 v h) (neg2 b47) (neg2 b90) (neg2 b41) b40 b85 (neg2 b6) (neg2 b61) b7
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b91 : v 91 := u5x4 h.g40.c7387 (neg2 b64) b5 b77 b40
  have b89 : ¬ v 89 := u5x4 h.g40.c7388 (neg2 b64) b5 b77 b40
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  exact u4x4 h.g28.c4699 (neg2 b54) b29 b82 b89

theorem d13171 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 77 ∨ v 40 ∨ ¬ v 6 ∨ ¬ v 64 ∨ ¬ v 61 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u4x1 h.g40.c7326 (neg2 b61) b40 b47
  have b5 : v 5 := u5x1 h.g40.c7389 (neg2 b64) b77 b40 b47
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d13172 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 40 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b78 : ¬ v 78 := u6x0 (d13164 v h) b40 b85 (neg2 b6) (neg2 b61) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b47 : v 47 := u7x0 (d13171 v h) b77 b40 (neg2 b6) (neg2 b64) (neg2 b61) (neg2 b34)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b90 : ¬ v 90 := u8x1 (d13170 v h) (neg2 b47) (neg2 b41) b40 b85 (neg2 b6) (neg2 b61) b7
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b33 : v 33 := u4x1 h.g40.c7324 (neg2 b61) b40 b90
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b91 : v 91 := u5x4 h.g40.c7387 (neg2 b64) b5 b77 b40
  exact u4x4 h.g47.c8306 (neg2 b55) b42 b75 (neg2 b91)

theorem d13173 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b78 : ¬ v 78 := u6x0 (d13164 v h) b40 b85 (neg2 b6) (neg2 b61) b7
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b41 : ¬ v 41 := u6x0 (d13172 v h) b40 b85 (neg2 b6) (neg2 b61) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b90 : ¬ v 90 := u5x1 (d13163 v h) b41 b40 (neg2 b61) b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  exact u4x4 h.g26.c4444 (neg2 b83) b48 b55 b69

theorem d13174 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 41 ∨ ¬ v 40 ∨ v 85 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b83 : v 83 := u4x2 h.g29.c4888 (neg2 b61) b29 b90
  have b78 : ¬ v 78 := u4x2 h.g29.c4891 (neg2 b61) b29 b90
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b47 : v 47 := u4x2 h.g26.c4462 (neg2 b83) b48 b69
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b76 : ¬ v 76 := u4x0 h.g21.c3778 b41 (neg2 b55) b68
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b54 : v 54 := u5x2 h.g24.c4120 (neg2 b71) b43 b48 b68
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  exact u5x5 h.g40.c7303 (neg2 b61) b33 b76 (neg2 b82) b90

theorem d13175 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 40 ∨ v 85 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b90 : v 90 := u6x0 (d13174 v h) b41 (neg2 b40) b85 (neg2 b61) b7
  have b56 : v 56 := u4x2 h.g22.c3958 (neg2 b90) b41 b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b42 : ¬ v 42 := u5x4 (d12881 v h) (neg2 b47) (neg2 b56) (neg2 b40) b48
  have b71 : ¬ v 71 := u5x0 h.g24.c4129 b43 (neg2 b56) b48 b68
  exact u4x4 h.g45.c8062 b7 b71 b42 b85

theorem d13176 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b40 : v 40 := u5x0 (d13173 v h) b85 (neg2 b6) (neg2 b61) b7
  have b41 : v 41 := u5x0 (d13175 v h) (neg2 b40) b85 (neg2 b61) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b43 : v 43 := u4x3 h.g29.c4893 (neg2 b61) b29 (neg2 b78)
  have b91 : v 91 := u4x1 (d11711 v h) (neg2 b64) (neg2 b78) b29
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b76 : v 76 := u4x2 h.g48.c8495 (neg2 b62) b42 (neg2 b91)
  exact u4x4 h.g25.c4273 (neg2 b76) b48 b47 b68

theorem d13177 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 40 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : v 85 := u4x0 (d13176 v h) (neg2 b6) (neg2 b61) b7
  have b78 : ¬ v 78 := u4x2 h.g29.c4892 (neg2 b61) b29 (neg2 b85)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b70 : v 70 := u5x4 h.g18.c3352 (neg2 b85) b29 b33 (neg2 b61)
  have b47 : v 47 := u4x3 h.g38.c7104 b5 b33 b78
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d13178 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : v 85 := u4x0 (d13176 v h) (neg2 b6) (neg2 b61) b7
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b41 : ¬ v 41 := u5x0 (d13177 v h) (neg2 b40) (neg2 b6) (neg2 b61) b7
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b33 : v 33 := u5x2 h.g18.c3352 (neg2 b85) b29 (neg2 b61) b70
  have b56 : v 56 := u5x2 h.g17.c3334 (neg2 b85) b29 (neg2 b61) b70
  have b54 : ¬ v 54 := u5x2 h.g17.c3343 (neg2 b85) b29 (neg2 b61) b70
  have b42 : ¬ v 42 := u4x3 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b35)
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  exact u5x5 (d12381 v h) b41 b54 (neg2 b69) b48 b42

theorem d13179 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b40 : ¬ v 40 := u4x0 (d13178 v h) (neg2 b6) (neg2 b61) b7
  have b85 : v 85 := u4x0 (d13176 v h) (neg2 b6) (neg2 b61) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b70 : ¬ v 70 := u7x6 (d10225 v h) (neg2 b61) (neg2 b36) b29 b48 b41 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b56 : v 56 := u5x2 h.g17.c3334 (neg2 b85) b29 (neg2 b61) b70
  exact u5x5 h.g44.c7846 (neg2 b56) b48 b75 b41 b89

theorem d13180 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : ¬ v 40 := u4x0 (d13178 v h) (neg2 b6) (neg2 b61) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b85 : v 85 := u4x0 (d13176 v h) (neg2 b6) (neg2 b61) b7
  have b84 : v 84 := u4x2 (d11712 v h) (neg2 b85) b29 (neg2 b64)
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b33 : v 33 := u5x2 h.g18.c3352 (neg2 b85) b29 (neg2 b61) b70
  have b56 : v 56 := u5x2 h.g17.c3334 (neg2 b85) b29 (neg2 b61) b70
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b75 : v 75 := u4x2 h.g44.c7845 (neg2 b56) b48 (neg2 b83)
  have b62 : v 62 := u4x3 h.g7.c894 (neg2 b84) b7 b5
  exact u4x4 h.g21.c3757 (neg2 b75) b40 (neg2 b62) b68

theorem d13181 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b85 : v 85 := u4x0 (d13176 v h) (neg2 b6) (neg2 b61) b7
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b78 : ¬ v 78 := u4x2 h.g29.c4892 (neg2 b61) b29 (neg2 b85)
  have b84 : v 84 := u4x2 (d11712 v h) (neg2 b85) b29 (neg2 b64)
  have b40 : ¬ v 40 := u4x0 (d13178 v h) (neg2 b6) (neg2 b61) b7
  have b41 : v 41 := u4x0 (d13179 v h) (neg2 b6) (neg2 b61) b7
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b70 : v 70 := u4x0 (d13180 v h) (neg2 b6) (neg2 b61) b7
  have b77 : v 77 := u4x2 h.g45.c8034 (neg2 b70) b48 (neg2 b83)
  have b47 : v 47 := u4x2 h.g26.c4463 (neg2 b83) b48 (neg2 b70)
  have b55 : v 55 := u4x2 h.g26.c4445 (neg2 b83) b48 (neg2 b70)
  have b49 : v 49 := u4x3 h.g45.c8067 b7 (neg2 b77) b78
  have b89 : v 89 := u5x4 h.g47.c8311 (neg2 b55) b42 (neg2 b77) (neg2 b84)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  exact u4x4 h.g40.c7325 (neg2 b61) b33 b40 (neg2 b89)

theorem d13182 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b6 : ¬ v 6 := u3x0 (d13181 v h) (neg2 b61) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b83 : v 83 := u4x2 h.g29.c4889 (neg2 b61) b29 (neg2 b85)
  have b56 : v 56 := u4x1 (d11560 v h) (neg2 b64) (neg2 b85) b6
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b70 : ¬ v 70 := u4x3 h.g26.c4454 (neg2 b83) b48 (neg2 b56)
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  exact u5x5 h.g17.c3343 (neg2 b85) b29 (neg2 b54) (neg2 b61) b70

theorem d13183 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 40 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b85 : ¬ v 85 := u3x0 (d13182 v h) (neg2 b61) b7
  have b6 : ¬ v 6 := u3x0 (d13181 v h) (neg2 b61) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b77 : v 77 := u5x2 h.g44.c7872 (neg2 b64) b6 (neg2 b83) b48
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b42 : v 42 := u4x2 h.g46.c8071 b7 (neg2 b77) b85
  have b69 : v 69 := u5x4 h.g16.c3154 (neg2 b78) b29 (neg2 b54) (neg2 b61)
  have b90 : v 90 := u4x3 h.g29.c4891 (neg2 b61) b29 (neg2 b78)
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  exact u4x4 h.g22.c3977 (neg2 b90) b41 b40 (neg2 b69)

theorem d13184 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 54 ∨ v 77 ∨ v 40 ∨ ¬ v 61 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u5x4 h.g16.c3154 (neg2 b78) b29 (neg2 b54) (neg2 b61)
  have b89 : v 89 := u4x3 h.g28.c4702 (neg2 b54) b29 (neg2 b78)
  exact u4x4 h.g41.c7523 (neg2 b69) b40 b77 (neg2 b89)

theorem d13185 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 78 ∨ v 77 ∨ v 42 ∨ v 76 ∨ v 83 ∨ v 40 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u4x3 h.g41.c7524 (neg2 b69) b40 b77
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b63 : v 63 := u5x3 h.g22.c3998 (neg2 b91) b42 b40 (neg2 b69)
  exact u11x11 (d13109 v h) b76 (neg2 b63) b42 (neg2 b91) (neg2 b5) b78 (neg2 b35) (neg2 b47) b85 (neg2 b61) b83

theorem d13186 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 69 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 61 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  exact u4x4 h.g28.c4699 (neg2 b54) b29 b82 b89

theorem d13187 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b85 : ¬ v 85 := u3x0 (d13182 v h) (neg2 b61) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b6 : ¬ v 6 := u3x0 (d13181 v h) (neg2 b61) b7
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b83 : ¬ v 83 := u4x0 (d13183 v h) b40 (neg2 b61) b7
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b90 : v 90 := u4x3 h.g29.c4888 (neg2 b61) b29 b83
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b41 : v 41 := u5x0 (d13163 v h) (neg2 b90) b40 (neg2 b61) b7
  have b76 : ¬ v 76 := u4x0 h.g25.c4264 b48 (neg2 b56) b68
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b84 : v 84 := u5x3 h.g44.c7868 (neg2 b64) b6 b77 (neg2 b90)
  have b55 : v 55 := u5x2 h.g7.c881 (neg2 b84) b7 b6 (neg2 b64)
  have b49 : v 49 := u4x1 h.g26.c4482 (neg2 b84) (neg2 b56) b48
  have b78 : ¬ v 78 := u6x0 (d13184 v h) (neg2 b54) b77 b40 (neg2 b61) b29
  have b69 : ¬ v 69 := u11x0 (d13185 v h) b78 b77 b42 b76 b83 b40 b85 (neg2 b5) (neg2 b35) (neg2 b61)
  have b33 : v 33 := u6x0 (d13186 v h) b69 (neg2 b54) b40 (neg2 b61) b29
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b70 : ¬ v 70 := u7x3 (d13012 v h) b47 b83 b48 (neg2 b35) (neg2 b43) b7
  exact u5x5 (d12194 v h) b40 (neg2 b89) b76 b70 b47

theorem d13188 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3039 b29 b50 (neg2 b61)
  have b64 : v 64 := u4x3 h.g15.c3037 b29 b50 (neg2 b61)
  have b6 : ¬ v 6 := u3x0 (d13181 v h) (neg2 b61) b7
  have b85 : ¬ v 85 := u3x0 (d13182 v h) (neg2 b61) b7
  have b40 : v 40 := u3x0 (d13187 v h) (neg2 b61) b7
  have b41 : v 41 := u5x0 (d13175 v h) (neg2 b40) b85 (neg2 b61) b7
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b83 : ¬ v 83 := u5x3 h.g44.c7872 (neg2 b64) b6 b77 b48
  have b43 : v 43 := u4x3 h.g29.c4890 (neg2 b61) b29 b83
  have b47 : v 47 := u4x3 h.g40.c7320 (neg2 b61) b33 b83
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d13189 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 83 ∨ ¬ v 54 ∨ v 77 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 40 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  have b41 : v 41 := u5x3 h.g44.c7875 (neg2 b64) b6 b77 b48
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b89 : ¬ v 89 := u5x0 h.g18.c3448 b33 (neg2 b54) b63 b70
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b55 : v 55 := u5x2 h.g7.c881 (neg2 b84) b7 b6 (neg2 b64)
  have b75 : v 75 := u5x2 h.g47.c8302 (neg2 b55) b42 (neg2 b84) b89
  have b12 : v 12 := u4x1 h.g9.c1297 (neg2 b75) b61 b68
  have b13 : ¬ v 13 := u4x2 h.g1.c208 (neg2 b12) (neg2 b40) (neg2 b41)
  have b8 : ¬ v 8 := u4x0 h.g1.c193 (neg2 b36) (neg2 b12) (neg2 b40)
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  exact u4x4 h.g8.c1098 b8 b50 b13 b14

theorem d13190 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 47 ∨ v 83 ∨ ¬ v 71 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b68 : v 68 := u5x4 h.g24.c4138 (neg2 b71) b43 b47 b48
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  exact u4x4 h.g15.c3035 b29 b50 b57 (neg2 b68)

theorem d13191 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 70 ∨ v 47 ∨ v 83 ∨ ¬ v 54 ∨ v 77 ∨ v 42 ∨ ¬ v 40 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : ¬ v 89 := u5x0 h.g18.c3448 b33 (neg2 b54) b63 b70
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b68 : ¬ v 68 := u5x0 h.g41.c7494 b33 b77 (neg2 b82) b47
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b64 : v 64 := u6x2 (d11040 v h) (neg2 b26) (neg2 b41) (neg2 b40) b50 (neg2 b36)
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  exact u4x4 h.g7.c882 (neg2 b84) b7 b55 b6

theorem d13192 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 42 ∨ ¬ v 40 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b47 : ¬ v 47 := u9x0 (d13189 v h) b83 (neg2 b54) b77 (neg2 b35) b42 (neg2 b40) b6 b7
  have b43 : v 43 := u5x0 (d13190 v h) b47 b83 (neg2 b71) b7
  have b70 : ¬ v 70 := u7x3 (d13012 v h) b47 b83 b48 (neg2 b35) (neg2 b43) b7
  have b33 : v 33 := u10x0 (d13191 v h) b70 b47 b83 (neg2 b54) b77 b42 (neg2 b40) b6 b7
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b64 : ¬ v 64 := u5x0 h.g44.c7875 b6 b77 b41 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b89 : v 89 := u5x4 h.g28.c4690 (neg2 b54) b29 (neg2 b71) b82
  have b19 : v 19 := u4x1 h.g12.c2323 (neg2 b89) b63 b70
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d13193 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 40 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b83 : v 83 := u6x0 (d13192 v h) b42 (neg2 b40) b85 b6 b7
  have b76 : ¬ v 76 := u4x1 h.g42.c7582 b6 (neg2 b83) b85
  have b55 : v 55 := u4x2 h.g7.c855 (neg2 b83) b6 b7
  have b64 : ¬ v 64 := u5x0 h.g44.c7872 b6 b77 (neg2 b83) b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b91 : ¬ v 91 := u5x4 h.g48.c8360 (neg2 b57) b7 b76 b42
  have b90 : v 90 := u5x4 h.g48.c8359 (neg2 b57) b7 b76 b42
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b39 : v 39 := u4x1 h.g38.c7036 (neg2 b69) b77 b91
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b41 : v 41 := u4x1 h.g22.c3967 (neg2 b90) (neg2 b55) b70
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39)
  have b75 : v 75 := u4x2 h.g44.c7845 (neg2 b56) b48 (neg2 b83)
  have b26 : ¬ v 26 := u6x0 (d11040 v h) (neg2 b41) b64 (neg2 b40) b50 (neg2 b36)
  have b82 : v 82 := u4x3 h.g36.c6699 (neg2 b56) b46 b32
  exact u4x4 h.g39.c7179 b26 (neg2 b75) (neg2 b82) b47

theorem d13194 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 77 ∨ ¬ v 42 ∨ ¬ v 40 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : ¬ v 64 := u5x0 h.g44.c7872 b6 b77 (neg2 b83) b48
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b47 : ¬ v 47 := u4x3 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  exact u4x4 h.g26.c4464 (neg2 b83) b48 b47 b49

theorem d13195 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 47 ∨ v 83 ∨ v 77 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b57 : ¬ v 57 := u5x0 h.g48.c8355 b7 b76 b83 b49
  have b64 : ¬ v 64 := u5x0 h.g44.c7869 b6 b77 b84 b48
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13196 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 83 ∨ v 77 ∨ ¬ v 42 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b49 : v 49 := u6x0 (d13195 v h) b47 b83 b77 b6 b7
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b71 : ¬ v 71 := u5x3 (d13190 v h) b43 b47 b83 b7
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d13197 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 42 ∨ ¬ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  exact u4x4 h.g23.c4014 b43 b50 b48 b49

theorem d13198 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 42 ∨ ¬ v 40 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : ¬ v 47 := u4x0 (d13197 v h) (neg2 b42) (neg2 b40) b7
  have b83 : ¬ v 83 := u6x0 (d13194 v h) b77 (neg2 b42) (neg2 b40) b6 b7
  exact u6x6 (d13196 v h) b47 b83 b77 (neg2 b42) b6 b7

theorem d13199 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b42 : v 42 := u5x0 (d13193 v h) (neg2 b40) b85 b6 b7
  have b47 : ¬ v 47 := u4x0 (d13197 v h) (neg2 b42) (neg2 b40) b7
  have b77 : v 77 := u5x0 (d13198 v h) (neg2 b42) (neg2 b40) b6 b7
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b49 : v 49 := u4x1 h.g25.c4296 (neg2 b77) b47 b61
  have b43 : v 43 := u4x3 h.g28.c4704 (neg2 b54) b29 (neg2 b78)
  exact u4x4 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42) (neg2 b49)

theorem d13200 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 42 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b43 : v 43 := u4x3 h.g28.c4704 (neg2 b54) b29 (neg2 b78)
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b90 : ¬ v 90 := u4x0 h.g8.c1044 b6 b56 b7
  have b91 : ¬ v 91 := u4x0 h.g8.c1071 b7 b56 b6
  have b57 : ¬ v 57 := u4x0 (d11718 v h) (neg2 b78) b90 b29
  have b64 : ¬ v 64 := u4x0 (d11711 v h) b91 (neg2 b78) b29
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13201 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 78 ∨ ¬ v 43 ∨ v 77 ∨ ¬ v 42 ∨ v 40 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b89 : v 89 := u4x3 h.g28.c4702 (neg2 b54) b29 (neg2 b78)
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b62 : v 62 := u5x3 h.g16.c3151 (neg2 b78) b29 (neg2 b54) b69
  have b33 : v 33 := u4x2 h.g40.c7352 (neg2 b62) b40 (neg2 b89)
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  have b35 : v 35 := u9x4 (d11757 v h) (neg2 b89) (neg2 b43) b40 (neg2 b33) b48 b7 b49 (neg2 b34)
  have b41 : v 41 := u4x3 h.g45.c8037 (neg2 b70) b48 b77
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d13202 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 49 ∨ ¬ v 42 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b71 : ¬ v 71 := u4x1 (d11660 v h) b54 b7 b6
  have b76 : ¬ v 76 := u5x0 h.g24.c4251 b48 b54 b61 b49
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b57 : ¬ v 57 := u5x0 h.g48.c8355 b7 b76 b83 b49
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d13203 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 42 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b77 : ¬ v 77 := u5x0 (d13200 v h) (neg2 b42) b85 b6 b7
  have b40 : ¬ v 40 := u4x0 (d13199 v h) b85 b6 b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b54 : v 54 := u5x0 (d13202 v h) b49 (neg2 b42) b6 b7
  have b78 : ¬ v 78 := u7x1 (d13201 v h) (neg2 b54) (neg2 b43) b77 (neg2 b42) b40 b7
  have b35 : v 35 := u4x1 h.g46.c8074 b7 b78 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b64 : ¬ v 64 := u5x0 h.g44.c7875 b6 b77 b41 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b62 : ¬ v 62 := u4x0 h.g40.c7333 b40 b76 b90
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b83 : v 83 := u5x3 h.g48.c8355 (neg2 b57) b7 b76 b49
  have b55 : v 55 := u5x2 h.g6.c852 (neg2 b83) b6 (neg2 b57) b7
  have b33 : v 33 := u10x0 (d9927 v h) (neg2 b42) (neg2 b82) b78 (neg2 b55) b40 b29 b62 b6 b70
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d13204 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b77 : ¬ v 77 := u5x0 (d13200 v h) (neg2 b42) b85 b6 b7
  have b43 : ¬ v 43 := u5x0 (d13203 v h) (neg2 b42) b85 b6 b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b41 : v 41 := u5x3 h.g44.c7875 (neg2 b64) b6 b77 b48
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  exact u4x4 h.g46.c8077 b7 b35 (neg2 b84) b85

theorem d13205 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : ¬ v 40 := u4x0 (d13199 v h) b85 b6 b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b42 : ¬ v 42 := u4x0 (d13204 v h) b85 b6 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b83 : ¬ v 83 := u5x3 h.g44.c7872 (neg2 b64) b6 b77 b48
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b55 : v 55 := u5x2 h.g7.c881 (neg2 b84) b7 b6 (neg2 b64)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  exact u4x4 h.g22.c3945 (neg2 b89) b40 b63 b42

theorem d13206 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b43 : v 43 := u4x0 (d13205 v h) b85 b6 b7
  have b40 : ¬ v 40 := u4x0 (d13199 v h) b85 b6 b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b42 : ¬ v 42 := u4x0 (d13204 v h) b85 b6 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b83 : ¬ v 83 := u5x3 h.g44.c7872 (neg2 b64) b6 b77 b48
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b55 : v 55 := u5x2 h.g7.c881 (neg2 b84) b7 b6 (neg2 b64)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b91 : ¬ v 91 := u5x4 h.g47.c8303 (neg2 b55) b42 b75 (neg2 b84)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b78 : ¬ v 78 := u4x2 (d11711 v h) (neg2 b64) b91 b29
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b47 : v 47 := u5x1 h.g40.c7355 (neg2 b63) b76 b83 (neg2 b89)
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  exact u8x8 (d13016 v h) (neg2 b46) b61 (neg2 b64) b42 (neg2 b47) (neg2 b84) (neg2 b43) b7

theorem d13207 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : ¬ v 64 := u4x0 (d13206 v h) b85 b6 b7
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b42 : ¬ v 42 := u4x0 (d13204 v h) b85 b6 b7
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b40 : ¬ v 40 := u4x0 (d13199 v h) b85 b6 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b91 : ¬ v 91 := u5x4 h.g47.c8303 (neg2 b55) b42 b75 (neg2 b84)
  have b49 : v 49 := u4x3 h.g47.c8307 (neg2 b55) b42 b75
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b78 : ¬ v 78 := u5x0 h.g16.c3151 b29 (neg2 b54) b62 b69
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b90 : v 90 := u5x4 h.g48.c8359 (neg2 b57) b7 b76 b42
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  exact u5x5 h.g44.c7841 (neg2 b56) b48 b75 b82 (neg2 b90)

theorem d13208 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : ¬ v 64 := u4x0 (d13206 v h) b85 b6 b7
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b42 : ¬ v 42 := u4x0 (d13204 v h) b85 b6 b7
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b40 : ¬ v 40 := u4x0 (d13199 v h) b85 b6 b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b78 : ¬ v 78 := u5x0 h.g16.c3151 b29 (neg2 b54) b62 b69
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b47 : v 47 := u4x1 h.g40.c7362 (neg2 b63) b76 b40
  have b49 : v 49 := u5x4 h.g48.c8361 (neg2 b57) b7 b76 b42
  have b91 : ¬ v 91 := u5x4 h.g48.c8360 (neg2 b57) b7 b76 b42
  have b90 : v 90 := u5x4 h.g48.c8359 (neg2 b57) b7 b76 b42
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  exact u5x5 h.g44.c7841 (neg2 b56) b48 b75 b82 (neg2 b90)

theorem d13209 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b40 : ¬ v 40 := u4x0 (d13199 v h) b85 b6 b7
  have b42 : ¬ v 42 := u4x0 (d13204 v h) b85 b6 b7
  have b35 : v 35 := u4x1 h.g46.c8080 b7 b42 b85
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b43 : v 43 := u4x0 (d13205 v h) b85 b6 b7
  have b64 : ¬ v 64 := u4x0 (d13206 v h) b85 b6 b7
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b84 : ¬ v 84 := u4x0 (d13207 v h) b85 b6 b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b89 : ¬ v 89 := u4x0 (d13208 v h) b85 b6 b7
  have b78 : ¬ v 78 := u5x3 h.g28.c4693 (neg2 b54) b29 (neg2 b71) b89
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b49 : v 49 := u5x4 h.g48.c8361 (neg2 b57) b7 b76 b42
  have b91 : ¬ v 91 := u5x4 h.g48.c8360 (neg2 b57) b7 b76 b42
  have b90 : v 90 := u5x4 h.g48.c8359 (neg2 b57) b7 b76 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  have b47 : v 47 := u4x1 h.g26.c4435 (neg2 b82) b48 b69
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b62 : v 62 := u5x4 (d9269 v h) b33 b40 (neg2 b82) b91
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b38 : v 38 := u4x0 h.g20.c3597 b40 (neg2 b62) b42
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38)
  have b2 : v 2 := u5x1 h.g32.c5430 (neg2 b57) b30 b83 b44
  have b3 : v 3 := u4x0 h.g33.c5808 b31 b78 b45
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b37) (neg2 b3) (neg2 b38)

theorem d13210 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 77 ∨ v 42 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b57 : ¬ v 57 := u4x1 (d11623 v h) b83 (neg2 b85) b29
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b76 : ¬ v 76 := u5x0 h.g25.c4258 b48 (neg2 b56) b61 b68
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b78 : ¬ v 78 := u4x1 (d11713 v h) (neg2 b64) (neg2 b85) b29
  have b55 : v 55 := u5x2 h.g7.c881 (neg2 b84) b7 b6 (neg2 b64)
  have b89 : v 89 := u5x4 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b47 : v 47 := u5x1 h.g40.c7358 (neg2 b63) b76 (neg2 b82) (neg2 b89)
  have b43 : v 43 := u5x1 h.g24.c4123 (neg2 b71) (neg2 b56) b61 b68
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  exact u8x8 (d13016 v h) (neg2 b46) b61 (neg2 b64) b42 (neg2 b47) (neg2 b84) (neg2 b43) b7

theorem d13211 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 89 ∨ ¬ v 40 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b41 : v 41 := u4x3 h.g44.c7848 (neg2 b56) b48 b75
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b57 : ¬ v 57 := u4x1 (d11623 v h) b83 (neg2 b85) b29
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b19 : v 19 := u4x0 h.g39.c7160 b33 (neg2 b82) (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7187 b33 (neg2 b82) (neg2 b89)
  have b15 : ¬ v 15 := u4x0 h.g2.c277 (neg2 b36) (neg2 b19) (neg2 b40)
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  have b21 : ¬ v 21 := u6x4 (d12861 v h) (neg2 b26) (neg2 b19) b57 b50 (neg2 b40)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d13212 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 75 ∨ ¬ v 40 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b47 : v 47 := u4x1 h.g24.c4240 (neg2 b75) b61 b68
  have b78 : ¬ v 78 := u4x1 (d11713 v h) (neg2 b64) (neg2 b85) b29
  have b43 : ¬ v 43 := u4x1 h.g4.c424 (neg2 b36) (neg2 b40) (neg2 b47)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  exact u5x5 h.g24.c4123 (neg2 b71) b43 (neg2 b56) b61 b68

theorem d13213 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 77 ∨ v 42 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : v 40 := u5x0 (d13210 v h) b77 b42 b6 b7
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b5 : v 5 := u4x0 (d11579 v h) (neg2 b85) b7 b6
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b64 : ¬ v 64 := u5x0 h.g44.c7872 b6 b77 (neg2 b83) b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b91 : ¬ v 91 := u5x4 h.g48.c8360 (neg2 b57) b7 b76 b42
  have b90 : v 90 := u5x4 h.g48.c8359 (neg2 b57) b7 b76 b42
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b38 : v 38 := u4x1 h.g34.c6388 (neg2 b69) b77 b91
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  have b33 : ¬ v 33 := u8x7 (d12592 v h) (neg2 b40) (neg2 b41) (neg2 b90) (neg2 b71) b7 (neg2 b5) b70
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  exact u7x7 (d12856 v h) (neg2 b43) (neg2 b63) (neg2 b54) b31 (neg2 b38) b33 (neg2 b40)

theorem d13214 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 42 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b40 : v 40 := u5x0 (d13210 v h) b77 b42 b6 b7
  have b57 : ¬ v 57 := u5x0 (d13213 v h) b77 b42 b6 b7
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b75 : ¬ v 75 := u5x1 (d13212 v h) b57 (neg2 b40) b6 b7
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  have b89 : ¬ v 89 := u5x1 (d13211 v h) b75 (neg2 b40) b6 b7
  have b55 : v 55 := u5x2 h.g7.c881 (neg2 b84) b7 b6 (neg2 b64)
  exact u5x5 h.g47.c8302 (neg2 b55) b42 b75 (neg2 b84) b89

theorem d13215 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b77 : v 77 := u4x0 (d13214 v h) b42 b6 b7
  have b55 : ¬ v 55 := u4x2 h.g21.c3801 (neg2 b77) b42 b61
  have b91 : ¬ v 91 := u4x3 h.g46.c8072 b7 (neg2 b77) b42
  have b84 : ¬ v 84 := u4x0 h.g7.c882 b7 b55 b6
  have b83 : ¬ v 83 := u4x0 h.g7.c855 b6 b55 b7
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b57 : ¬ v 57 := u4x1 (d11623 v h) b83 (neg2 b85) b29
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d13216 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b42 : v 42 := u3x0 (d13215 v h) b6 b7
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b49 : v 49 := u4x1 h.g25.c4287 (neg2 b77) (neg2 b56) b61
  have b82 : v 82 := u4x2 h.g28.c4700 (neg2 b54) b29 (neg2 b85)
  have b78 : ¬ v 78 := u4x2 h.g28.c4703 (neg2 b54) b29 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g4.c426 (neg2 b36) (neg2 b42) (neg2 b49)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b70 : ¬ v 70 := u7x6 (d10223 v h) b43 b29 b76 (neg2 b77) b48 b7
  have b63 : v 63 := u5x3 h.g17.c3340 (neg2 b85) b29 (neg2 b54) b70
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b47 : v 47 := u4x1 h.g40.c7359 (neg2 b63) b76 (neg2 b82)
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  have b75 : v 75 := u4x2 h.g44.c7845 (neg2 b56) b48 (neg2 b83)
  have b40 : ¬ v 40 := u5x2 (d12881 v h) (neg2 b47) (neg2 b56) b48 (neg2 b42)
  exact u4x4 h.g21.c3755 (neg2 b75) b40 b61 (neg2 b69)

theorem d13217 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b77 : ¬ v 77 := u3x0 (d13216 v h) b6 b7
  have b42 : v 42 := u3x0 (d13215 v h) b6 b7
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b64 : ¬ v 64 := u5x0 h.g44.c7872 b6 b77 (neg2 b83) b48
  have b49 : v 49 := u4x3 h.g26.c4455 (neg2 b83) b48 (neg2 b56)
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  exact u4x4 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42) (neg2 b49)

theorem d13218 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr z)
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : v 85 := u3x0 (d13209 v h) b6 b7
  have b42 : v 42 := u3x0 (d13215 v h) b6 b7
  have b77 : ¬ v 77 := u3x0 (d13216 v h) b6 b7
  have b83 : ¬ v 83 := u3x0 (d13217 v h) b6 b7
  have b57 : ¬ v 57 := u4x1 (d11623 v h) b83 (neg2 b85) b29
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  exact u5x5 h.g44.c7875 (neg2 b64) b6 b77 b41 b48

theorem d13219 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 57 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b40 : v 40 := u4x1 h.g21.c3754 (neg2 b75) b61 b68
  have b47 : v 47 := u4x1 h.g24.c4240 (neg2 b75) b61 b68
  exact u5x5 (d12881 v h) (neg2 b47) (neg2 b56) (neg2 b40) b48 (neg2 b42)

theorem d13220 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 64 ∨ v 83 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b57 : ¬ v 57 := u4x1 (d11623 v h) b83 (neg2 b85) b29
  have b84 : v 84 := u4x2 (d11712 v h) (neg2 b85) b29 (neg2 b64)
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b56 : ¬ v 56 := u4x0 (d13219 v h) b57 (neg2 b42) b7
  have b63 : v 63 := u4x1 (d11549 v h) b56 (neg2 b85) b7
  have b43 : v 43 := u4x1 h.g30.c4944 (neg2 b63) b29 b83
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b76 : v 76 := u4x2 h.g49.c8520 (neg2 b63) b49 (neg2 b84)
  have b55 : v 55 := u4x2 h.g26.c4470 (neg2 b84) b49 (neg2 b63)
  exact u4x4 h.g44.c7830 (neg2 b55) b41 (neg2 b76) b48

theorem d13221 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 43 ∨ v 41 ∨ v 68 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b47 : v 47 := u4x2 h.g25.c4273 (neg2 b76) b48 b68
  have b40 : v 40 := u5x2 h.g21.c3781 (neg2 b76) b41 b61 b68
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d13222 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 90 ∨ v 41 ∨ v 56 ∨ v 68 ∨ ¬ v 64 ∨ v 83 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b76 : ¬ v 76 := u5x0 (d13221 v h) (neg2 b43) b41 b68 b7
  have b63 : ¬ v 63 := u5x0 h.g49.c8515 b49 b76 b83 b90
  have b91 : ¬ v 91 := u4x0 h.g8.c1065 b7 b56 b63
  have b84 : v 84 := u4x3 (d11710 v h) b91 (neg2 b64) b29
  have b47 : v 47 := u4x2 h.g26.c4491 (neg2 b84) b49 b48
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b40 : ¬ v 40 := u4x2 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b47)
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  exact u5x5 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41 b68

theorem d13223 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 64 ∨ v 83 ∨ v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u5x0 (d13220 v h) (neg2 b64) b83 (neg2 b42) b7
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b56 : ¬ v 56 := u4x0 (d13219 v h) b57 (neg2 b42) b7
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b43 : ¬ v 43 := u9x0 (d13222 v h) b90 b41 b56 b68 (neg2 b64) b83 (neg2 b42) b7
  have b49 : v 49 := u4x3 h.g23.c4014 b43 b50 b48
  have b78 : ¬ v 78 := u4x1 (d11546 v h) (neg2 b64) b43 b29
  have b5 : v 5 := u9x8 (d10459 v h) b78 b7 b85 b57 (neg2 b35) b43 (neg2 b42) (neg2 b49)
  have b71 : v 71 := u4x1 h.g45.c8056 b7 b78 b85
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b47 : v 47 := u5x1 (d13190 v h) b43 b83 (neg2 b71) b7
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b62 : v 62 := u5x3 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b69
  exact u5x5 h.g40.c7348 (neg2 b62) b40 b33 (neg2 b82) b90

theorem d13224 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 83 ∨ v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b43 : v 43 := u4x3 (d11543 v h) b83 (neg2 b57) b29
  have b90 : v 90 := u4x3 (d11624 v h) b83 (neg2 b57) b29
  have b49 : ¬ v 49 := u4x3 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42)
  have b76 : v 76 := u5x2 h.g48.c8355 (neg2 b57) b7 b83 b49
  have b35 : v 35 := u5x2 h.g48.c8373 (neg2 b57) b7 b83 b49
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b70 : v 70 := u4x3 h.g22.c3958 (neg2 b90) b41 b56
  exact u4x4 h.g45.c8037 (neg2 b70) b48 b77 b41

theorem d13225 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b57 : ¬ v 57 := u5x0 (d13224 v h) b83 b77 (neg2 b42) b7
  have b64 : v 64 := u4x3 h.g15.c3034 b29 b50 b57
  exact u6x6 (d13223 v h) b57 (neg2 b64) b83 b77 (neg2 b42) b7

theorem d13226 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b83 : v 83 := u4x0 (d13225 v h) b77 (neg2 b42) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b50 : ¬ v 50 := u2x0 (d13142 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b35 : v 35 := u4x3 h.g15.c3036 b29 b50 b57
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b47 : v 47 := u4x2 h.g26.c4462 (neg2 b83) b48 b69
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b40 : ¬ v 40 := u4x2 (d13197 v h) (neg2 b47) (neg2 b42) b7
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  exact u5x5 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41 b68

theorem d13227 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b57 : v 57 := u4x0 (d13226 v h) b77 (neg2 b42) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b83 : v 83 := u4x0 (d13225 v h) b77 (neg2 b42) b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4453 (neg2 b83) b48 b69
  have b47 : v 47 := u4x2 h.g26.c4462 (neg2 b83) b48 b69
  have b55 : v 55 := u4x2 h.g26.c4444 (neg2 b83) b48 b69
  have b91 : ¬ v 91 := u4x0 h.g8.c1068 b7 b56 (neg2 b57)
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b40 : ¬ v 40 := u4x2 (d13197 v h) (neg2 b47) (neg2 b42) b7
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g44.c7830 (neg2 b55) b41 b48
  have b5 : v 5 := u5x1 h.g39.c7198 (neg2 b57) b76 b40 b90
  have b33 : v 33 := u6x0 (d9471 v h) b91 b40 b90 (neg2 b75) (neg2 b55)
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d13228 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b34 : v 34 := u2x0 (d13096 v h) b7
  have b41 : v 41 := u4x0 (d13227 v h) b77 (neg2 b42) b7
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x0 (d13226 v h) b77 (neg2 b42) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b83 : v 83 := u4x0 (d13225 v h) b77 (neg2 b42) b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b29 : ¬ v 29 := u2x0 (d12968 v h) b7
  have b85 : ¬ v 85 := u4x1 (d11563 v h) (neg2 b57) b56 b7
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b90 : v 90 := u4x2 (d11718 v h) (neg2 b57) (neg2 b78) b29
  have b5 : v 5 := u4x2 (d11652 v h) (neg2 b57) (neg2 b78) b7
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  have b27 : v 27 := u4x1 h.g15.c2986 (neg2 b90) b56 b70
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b15 : ¬ v 15 := u4x0 h.g2.c278 (neg2 b36) (neg2 b20) (neg2 b41)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b59 : ¬ v 59 := u4x2 h.g10.c1761 b15 b19 b21
  have b24 : v 24 := u4x0 h.g12.c2460 b26 b59 b28
  have b31 : v 31 := u4x0 h.g15.c3108 b33 b59 b35
  exact u4x4 h.g2.c329 (neg2 b24) (neg2 b31) (neg2 b27) (neg2 b34)

theorem d13229 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 42 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr z))
  have b6 : v 6 := u2x0 (d13218 v h) b7
  have b61 : ¬ v 61 := u2x0 (d13188 v h) b7
  have b48 : ¬ v 48 := u2x0 (d13162 v h) b7
  have b83 : v 83 := u4x0 (d13225 v h) b77 (neg2 b42) b7
  have b41 : v 41 := u4x0 (d13227 v h) b77 (neg2 b42) b7
  have b56 : v 56 := u4x0 (d13228 v h) b77 (neg2 b42) b7
  have b69 : v 69 := u4x3 h.g26.c4453 (neg2 b83) b48 (neg2 b56)
  have b75 : v 75 := u4x2 h.g44.c7845 (neg2 b56) b48 (neg2 b83)
  have b40 : v 40 := u4x1 h.g21.c3755 (neg2 b75) b61 (neg2 b69)
  have b5 : v 5 := u4x1 h.g5.c651 (neg2 b75) b61 b7
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d13230 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c381 (neg2 b29) (neg2 b36) (neg2 b32) (neg2 b39)

theorem d13232 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 15 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g2.c276 (neg2 b15) (neg2 b36) (neg2 b18) (neg2 b39)

theorem d13234 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g2.c279 (neg2 b15) (neg2 b36) (neg2 b21) (neg2 b42)

theorem d13235 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c341 (neg2 b22) (neg2 b36) (neg2 b27) (neg2 b41)

theorem d13236 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 22 ∨ ¬ v 39 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c339 (neg2 b22) (neg2 b36) (neg2 b25) (neg2 b39)

theorem d13237 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33) (neg2 b40)

theorem d13238 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 34 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c383 (neg2 b29) (neg2 b36) (neg2 b34) (neg2 b41)

theorem d13240 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g2.c277 (neg2 b15) (neg2 b36) (neg2 b19) (neg2 b40)

theorem d13241 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g2.c278 (neg2 b15) (neg2 b36) (neg2 b20) (neg2 b41)

theorem d13242 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 43 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g4.c426 (neg2 b36) (neg2 b43) (neg2 b42) (neg2 b49)

theorem d13243 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g4.c424 (neg2 b36) (neg2 b43) (neg2 b40) (neg2 b47)

theorem d13245 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c380 (neg2 b29) (neg2 b36) (neg2 b31) (neg2 b38)

theorem d13246 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 15 ∨ ¬ v 38 := by
  apply Classical.byContradiction
  intro rejected
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g2.c275 (neg2 b15) (neg2 b36) (neg2 b17) (neg2 b38)

theorem d13248 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 38 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g4.c422 (neg2 b36) (neg2 b43) (neg2 b38) (neg2 b45)

theorem d13249 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c379 (neg2 b29) (neg2 b36) (neg2 b30) (neg2 b37)

theorem d13250 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 22 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c340 (neg2 b22) (neg2 b36) (neg2 b26) (neg2 b40)

theorem d13252 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g1.c193 (neg2 b8) (neg2 b36) (neg2 b12) (neg2 b40)

theorem d13253 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g1.c194 (neg2 b8) (neg2 b36) (neg2 b13) (neg2 b41)

theorem d13254 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 8 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g1.c195 (neg2 b8) (neg2 b36) (neg2 b14) (neg2 b42)

theorem d13256 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c384 (neg2 b29) (neg2 b36) (neg2 b35) (neg2 b42)

theorem d13257 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g3.c342 (neg2 b22) (neg2 b36) (neg2 b28) (neg2 b42)

theorem d13258 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g4.c425 (neg2 b36) (neg2 b43) (neg2 b41) (neg2 b48)

theorem d13259 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 37 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g4.c421 (neg2 b36) (neg2 b43) (neg2 b37) (neg2 b44)

theorem d13260 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 39 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u4x4 h.g4.c423 (neg2 b36) (neg2 b43) (neg2 b39) (neg2 b46)

theorem d13263 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 22 ∨ v 33 ∨ v 89 ∨ ¬ v 42 ∨ v 62 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u8x8 (d9961 v h) (neg2 b42) (neg2 b36) b89 (neg2 b22) (neg2 b53) b33 (neg2 b29) b62

theorem d13268 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 35 ∨ v 34 ∨ v 43 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 84 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  exact u9x9 (d10295 v h) (neg2 b84) b34 b43 b35 (neg2 b29) b42 (neg2 b36) b5 (neg2 b70)

end Cached8101.SevenCore
