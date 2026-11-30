import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup12

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12445 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 21 ∨ v 50 ∨ v 64 ∨ ¬ v 43 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : ¬ v 8 := u4x0 h.g1.c216 (neg2 b43) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x0 h.g1.c147 (neg2 b20) (neg2 b14) (neg2 b21)
  exact u4x4 h.g8.c1096 b8 b50 b13 b64

theorem d12446 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 64 ∨ v 54 ∨ ¬ v 29 ∨ v 70 ∨ ¬ v 43 ∨ ¬ v 89 ∨ ¬ v 7 ∨ v 62 ∨ v 40 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 34 ∨ ¬ v 49 ∨ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b50 : ¬ v 50 := u5x0 (d12370 v h) (neg2 b90) b47 b6 b48
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b77 : v 77 := u5x2 h.g41.c7521 (neg2 b69) b40 (neg2 b82) b47
  have b26 : v 26 := u14x0 (d12443 v h) (neg2 b77) (neg2 b82) b50 (neg2 b90) b64 b54 b70 (neg2 b43) (neg2 b89) (neg2 b7) b62 (neg2 b5) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  have b27 : v 27 := u4x2 h.g12.c2392 b22 b50 b64
  have b21 : v 21 := u8x0 (d12444 v h) (neg2 b26) (neg2 b77) (neg2 b82) b54 (neg2 b7) b62 (neg2 b5)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b20 : v 20 := u4x2 h.g12.c2329 (neg2 b89) b19 b70
  have b14 : ¬ v 14 := u7x0 (d12445 v h) (neg2 b20) (neg2 b21) b50 b64 (neg2 b43) (neg2 b49)
  have b13 : v 13 := u4x3 h.g9.c1341 (neg2 b77) b14 b54
  have b12 : v 12 := u4x1 h.g9.c1488 (neg2 b82) b62 b14
  exact u4x4 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b13) (neg2 b27)

theorem d12447 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 69 ∨ ¬ v 43 ∨ ¬ v 7 ∨ v 62 ∨ ¬ v 5 ∨ ¬ v 78 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  exact u5x5 h.g11.c2026 (neg2 b78) b15 b19 b62 b69

theorem d12448 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : ¬ v 40 := u7x0 (d12439 v h) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b7 : v 7 := u6x0 (d12440 v h) (neg2 b57) b6 b34 b35 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b43 : v 43 := u4x3 h.g28.c4716 (neg2 b55) b36 b75
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b90 : ¬ v 90 := u17x0 (d12446 v h) b64 b54 (neg2 b29) b70 (neg2 b43) (neg2 b89) (neg2 b7) b62 b40 b6 (neg2 b5) (neg2 b33) b34 (neg2 b49) b35 b48
  have b77 : ¬ v 77 := u5x3 (d9045 v h) b42 b35 b90 (neg2 b55)
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b21 : ¬ v 21 := u8x0 (d12447 v h) b69 (neg2 b43) (neg2 b7) b62 (neg2 b5) (neg2 b78) (neg2 b49)
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b31 : v 31 := u5x1 h.g18.c3393 (neg2 b87) b56 b34 b35
  have b3 : v 3 := u5x1 h.g7.c961 (neg2 b87) b56 b6 b70
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d12449 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 82 ∨ ¬ v 29 ∨ v 55 ∨ v 62 ∨ ¬ v 33 ∨ ¬ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  have b15 : v 15 := u5x1 h.g11.c2010 (neg2 b78) b55 b62 b21
  exact u4x4 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19) (neg2 b33)

theorem d12450 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : ¬ v 40 := u7x0 (d12439 v h) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b7 : v 7 := u6x0 (d12440 v h) (neg2 b57) b6 b34 b35 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b55 : ¬ v 55 := u7x0 (d12448 v h) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b69 : v 69 := u4x1 (d11572 v h) (neg2 b57) (neg2 b78) b55
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b77 : v 77 := u5x2 h.g41.c7518 (neg2 b69) b40 b84 b47
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b61 : v 61 := u5x3 h.g21.c3808 (neg2 b77) b42 b40 b68
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b54 : ¬ v 54 := u5x2 h.g18.c3480 (neg2 b90) b34 (neg2 b61) b35
  have b56 : v 56 := u5x2 h.g18.c3469 (neg2 b90) b34 (neg2 b61) b70
  have b82 : v 82 := u5x3 h.g44.c7858 (neg2 b56) b48 b34 b89
  have b21 : v 21 := u7x0 (d12449 v h) (neg2 b82) (neg2 b29) b55 b62 (neg2 b33) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b73 : v 73 := u4x1 h.g39.c7146 b19 b40 b47
  have b45 : v 45 := u5x1 h.g24.c4192 (neg2 b73) b47 b48 b68
  exact u7x7 (d9184 v h) (neg2 b7) (neg2 b45) (neg2 b21) (neg2 b73) (neg2 b49) b54 b68

theorem d12451 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 21 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 78 ∨ ¬ v 49 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u4x2 (d11571 v h) b62 (neg2 b78) b55
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b15 : v 15 := u4x0 h.g10.c1762 b19 b20 b64
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d12452 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 55 ∨ ¬ v 21 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b75 : ¬ v 75 := u4x1 h.g39.c7154 b19 b40 (neg2 b89)
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b70 : v 70 := u4x3 h.g12.c2329 (neg2 b89) b19 b20
  exact u4x4 h.g25.c4274 (neg2 b76) b48 b47 (neg2 b70)

theorem d12453 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : v 55 := u8x0 (d12451 v h) (neg2 b21) b62 (neg2 b6) (neg2 b5) (neg2 b78) (neg2 b49) b48
  have b19 : v 19 := u8x0 (d12452 v h) (neg2 b55) (neg2 b21) (neg2 b6) (neg2 b5) b35 b48 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b21)
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  exact u6x6 (d12247 v h) b48 (neg2 b85) (neg2 b55) b47 b34 b36

theorem d12454 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 20 ∨ ¬ v 19 ∨ v 21 ∨ ¬ v 33 ∨ v 34 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b15 : v 15 := u4x0 h.g10.c1746 b50 b20 b21
  exact u4x4 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19) (neg2 b33)

theorem d12455 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 55 ∨ v 21 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u6x0 (d12450 v h) (neg2 b5) (neg2 b33) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b80 : v 80 := u4x2 h.g42.c7644 b20 b34 b48
  have b50 : v 50 := u7x0 (d12454 v h) b20 (neg2 b19) b21 (neg2 b33) b34 b35
  have b7 : v 7 := u4x2 (d11582 v h) (neg2 b50) (neg2 b57) (neg2 b78)
  have b69 : v 69 := u4x1 (d11655 v h) (neg2 b57) (neg2 b78) (neg2 b50)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b75 : ¬ v 75 := u4x2 h.g41.c7531 (neg2 b69) b40 b91
  have b85 : ¬ v 85 := u6x1 (d12247 v h) b48 (neg2 b55) b47 b34 b36
  have b3 : v 3 := u4x0 h.g33.c5791 b71 (neg2 b80) b85
  have b54 : v 54 := u4x2 h.g11.c1989 (neg2 b77) b21 b20
  have b31 : v 31 := u5x1 h.g33.c5981 (neg2 b54) b75 (neg2 b80) (neg2 b87)
  exact u4x4 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5) (neg2 b33)

theorem d12456 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 62 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : v 6 := u6x0 (d12450 v h) (neg2 b5) (neg2 b33) b35 b48 b36
  have b21 : ¬ v 21 := u7x0 (d12453 v h) b62 (neg2 b6) (neg2 b5) b35 b48 b36
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b19 : ¬ v 19 := u8x0 (d12455 v h) (neg2 b55) b21 (neg2 b5) (neg2 b33) b35 b48 b36
  have b75 : ¬ v 75 := u4x1 h.g39.c7154 b19 b40 (neg2 b89)
  have b84 : ¬ v 84 := u4x0 h.g11.c2190 b21 b19 b62
  have b82 : ¬ v 82 := u4x0 h.g11.c2136 b19 b62 b21
  have b73 : v 73 := u4x1 h.g38.c7145 b19 b40 (neg2 b89)
  have b38 : v 38 := u4x1 h.g33.c6011 (neg2 b55) b75 (neg2 b87)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  exact u5x5 h.g5.c580 (neg2 b73) b3 b54 (neg2 b57) b68

theorem d12457 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u6x0 (d12450 v h) (neg2 b5) (neg2 b33) b35 b48 b36
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b21 : ¬ v 21 := u7x0 (d12453 v h) b62 (neg2 b6) (neg2 b5) b35 b48 b36
  have b91 : ¬ v 91 := u4x3 h.g46.c8135 b21 b35 b42
  have b55 : ¬ v 55 := u7x0 (d12456 v h) b62 (neg2 b5) (neg2 b33) b35 b48 b36
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b69 : v 69 := u4x2 (d11570 v h) b62 b55 (neg2 b78)
  have b82 : ¬ v 82 := u7x1 (d12449 v h) b21 (neg2 b29) b55 b62 (neg2 b33) (neg2 b78)
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  exact u4x4 h.g48.c8485 (neg2 b61) b35 b42 b90

theorem d12458 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : v 6 := u6x0 (d12450 v h) (neg2 b5) (neg2 b33) b35 b48 b36
  have b62 : v 62 := u6x0 (d12457 v h) (neg2 b5) (neg2 b33) b35 b48 b36
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  exact u5x5 h.g44.c7865 (neg2 b56) b48 b34 b41 (neg2 b90)

theorem d12459 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4264 b48 (neg2 b56) b68
  have b71 : ¬ v 71 := u5x0 h.g20.c3633 b36 b54 (neg2 b62) b42
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  exact u4x4 h.g29.c4904 (neg2 b62) b36 b76 (neg2 b85)

theorem d12460 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 71 ∨ v 64 ∨ v 5 ∨ ¬ v 33 ∨ v 34 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b43 : v 43 := u4x0 h.g23.c4021 (neg2 b56) b48 b64
  have b47 : v 47 := u4x3 h.g38.c7089 b5 b71 (neg2 b82)
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u3x3 (d10810 v h) b29 (neg2 b85) b36

theorem d12461 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u5x0 (d12458 v h) (neg2 b33) b35 b48 b36
  have b62 : ¬ v 62 := u5x0 (d12459 v h) b5 b35 b48 b36
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  have b69 : v 69 := u4x2 (d11576 v h) b62 (neg2 b78) b5
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b56 : ¬ v 56 := u8x0 (d12460 v h) b71 b64 b5 (neg2 b33) b34 b48 b36
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b54 : v 54 := u4x2 h.g21.c3792 (neg2 b77) b42 b61
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  exact u4x4 h.g38.c7088 b5 b71 (neg2 b82) (neg2 b89)

theorem d12462 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b33 : ¬ v 33 := u4x0 (d12461 v h) b35 b48 b36
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3492 b34 b33 b35
  have b62 : ¬ v 62 := u5x4 (d9367 v h) b35 b33 b34 b42
  have b91 : ¬ v 91 := u4x0 h.g19.c3519 b35 b33 b34
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b69 : v 69 := u4x2 (d11570 v h) b62 b55 (neg2 b78)
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  exact u4x4 h.g31.c5092 (neg2 b69) b36 b77 b91

theorem d12463 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 61 ∨ ¬ v 43 ∨ v 85 ∨ ¬ v 91 ∨ v 54 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ ¬ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b63 : ¬ v 63 := u5x0 h.g49.c8522 b49 b76 b42 (neg2 b91)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b40 : v 40 := u4x2 h.g22.c3999 (neg2 b91) b42 b63
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b47 : v 47 := u4x1 h.g24.c4242 (neg2 b75) b61 b49
  have b5 : v 5 := u4x1 h.g5.c649 (neg2 b75) b61 b68
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d12464 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 43 ∨ v 54 ∨ v 90 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b29 : v 29 := u4x2 (d11625 v h) (neg2 b57) b90 b36
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12465 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 54 ∨ v 90 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b85 : ¬ v 85 := u5x4 h.g31.c5090 (neg2 b69) b36 b77 (neg2 b78)
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b57 : ¬ v 57 := u6x0 (d12464 v h) (neg2 b43) b54 b90 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b64 : ¬ v 64 := u4x0 (d11727 v h) b62 (neg2 b78) (neg2 b50)
  have b61 : v 61 := u13x1 (d12463 v h) b55 (neg2 b43) b85 (neg2 b91) b54 (neg2 b78) b34 b33 b62 (neg2 b35) b48 b42
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  exact u4x4 h.g26.c4446 (neg2 b83) b48 b55 b49

theorem d12466 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 90 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b77 : v 77 := u10x0 (d12465 v h) b54 b90 (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b49 : v 49 := u4x1 h.g25.c4284 (neg2 b77) b54 b48
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b40 : v 40 := u4x2 h.g40.c7324 (neg2 b61) b33 b90
  have b83 : v 83 := u4x2 h.g40.c7318 (neg2 b61) b33 b90
  have b29 : v 29 := u4x1 h.g29.c4894 (neg2 b61) b36 b90
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b68 : ¬ v 68 := u4x0 h.g45.c7998 b34 (neg2 b83) b48
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b12 : ¬ v 12 := u4x0 h.g1.c208 (neg2 b40) (neg2 b13) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b57 : ¬ v 57 := u4x0 (d11640 v h) b76 b43 b36
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  have b8 : v 8 := u4x0 h.g8.c1108 b12 b57 b64
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  exact u4x4 h.g1.c131 (neg2 b8) (neg2 b15) (neg2 b13) (neg2 b20)

theorem d12467 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 64 ∨ ¬ v 7 ∨ v 55 ∨ v 61 ∨ v 68 ∨ ¬ v 78 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u5x4 h.g25.c4311 (neg2 b78) b43 b55 b48
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b47 : v 47 := u4x1 h.g23.c4030 b43 b48 b64
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  exact u4x4 h.g5.c649 (neg2 b75) b5 b61 b68

theorem d12468 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 61 ∨ v 68 ∨ ¬ v 82 ∨ ¬ v 41 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u4x2 h.g21.c3810 (neg2 b77) b42 b61
  have b55 : ¬ v 55 := u5x2 h.g21.c3799 (neg2 b77) b42 b61 b68
  have b7 : v 7 := u4x2 (d11571 v h) b62 (neg2 b78) b55
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b43 : v 43 := u9x0 (d12467 v h) b64 (neg2 b7) b55 b61 b68 (neg2 b78) b48 b36
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b85 : ¬ v 85 := u5x4 (d9286 v h) b49 b42 (neg2 b77) b36
  have b56 : ¬ v 56 := u4x2 h.g25.c4287 (neg2 b77) b49 b61
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b31 : v 31 := u11x6 (d9437 v h) b34 b33 (neg2 b77) b70 b55 (neg2 b35) (neg2 b78) (neg2 b29) b62 b42
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b87 : v 87 := u4x3 h.g39.c7159 b19 b33 (neg2 b82)
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  exact u5x5 h.g7.c961 (neg2 b87) b3 b56 b6 b70

theorem d12469 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 6 ∨ v 70 ∨ ¬ v 7 ∨ v 49 ∨ v 61 ∨ v 68 ∨ ¬ v 82 ∨ v 34 ∨ v 33 ∨ ¬ v 35 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : ¬ v 75 := u4x0 h.g10.c1945 b19 b61 b68
  have b87 : v 87 := u4x3 h.g39.c7159 b19 b33 (neg2 b82)
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b31 : v 31 := u5x1 h.g18.c3391 (neg2 b87) b56 b34 b70
  have b3 : v 3 := u5x1 h.g7.c961 (neg2 b87) b56 b6 b70
  exact u4x4 h.g0.c78 (neg2 b3) (neg2 b31) (neg2 b7) (neg2 b35)

theorem d12470 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 55 ∨ ¬ v 47 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 78 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u4x2 (d11571 v h) b62 (neg2 b78) b55
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  exact u5x5 h.g11.c2010 (neg2 b78) b15 b55 b62 b21

theorem d12471 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 64 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 61 ∨ v 68 ∨ ¬ v 82 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b47 : v 47 := u4x1 h.g26.c4431 (neg2 b82) b62 b49
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : v 7 := u4x2 (d11571 v h) b62 (neg2 b78) b55
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b19 : ¬ v 19 := u7x0 (d12470 v h) b55 (neg2 b47) (neg2 b5) (neg2 b43) (neg2 b78) b62
  have b75 : ¬ v 75 := u4x0 h.g10.c1945 b19 b61 b68
  have b21 : v 21 := u4x3 h.g11.c2136 (neg2 b82) b19 b62
  have b6 : v 6 := u12x1 (d12469 v h) b19 b70 (neg2 b7) b49 b61 b68 (neg2 b82) b34 b33 (neg2 b35) b42
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  exact u4x4 h.g10.c1744 b15 b50 b20 b64

theorem d12472 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 91 ∨ v 61 ∨ v 68 ∨ v 90 ∨ ¬ v 69 ∨ v 34 ∨ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b75 : v 75 := u4x2 h.g47.c8306 (neg2 b55) b42 (neg2 b91)
  have b63 : v 63 := u5x3 h.g22.c3989 (neg2 b91) b42 (neg2 b55) (neg2 b69)
  have b71 : ¬ v 71 := u5x0 h.g20.c3639 b36 (neg2 b55) b61 b42
  have b40 : v 40 := u5x0 (d10938 v h) b90 b33 (neg2 b75) b42
  have b19 : v 19 := u4x1 h.g10.c1945 (neg2 b75) b61 b68
  have b56 : ¬ v 56 := u6x0 (d12168 v h) (neg2 b63) b68 b48 b49 b34
  have b7 : v 7 := u4x0 h.g45.c8063 b71 b42 (neg2 b91)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  exact u4x4 h.g12.c2367 (neg2 b91) b21 b56 b20

theorem d12473 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 90 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : v 54 := u9x0 (d12466 v h) b90 (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b68 : ¬ v 68 := u5x4 h.g17.c3266 (neg2 b82) b33 (neg2 b54) b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b77 : ¬ v 77 := u11x0 (d12468 v h) b61 b68 (neg2 b82) (neg2 b41) (neg2 b78) b34 b33 b62 b48 b36
  have b85 : ¬ v 85 := u5x4 h.g31.c5090 (neg2 b69) b36 b77 (neg2 b78)
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b55 : ¬ v 55 := u12x0 (d12472 v h) b49 (neg2 b5) (neg2 b91) b61 b68 b90 (neg2 b69) b34 b33 b48 b36
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  exact u14x14 (d12471 v h) b55 b64 b49 (neg2 b5) (neg2 b43) b61 b68 (neg2 b82) (neg2 b78) b34 b33 b62 b48 b36

theorem d12474 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u9x0 (d12466 v h) b90 (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b68 : ¬ v 68 := u5x4 h.g17.c3266 (neg2 b82) b33 (neg2 b54) b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b77 : ¬ v 77 := u11x0 (d12468 v h) b61 b68 (neg2 b82) (neg2 b41) (neg2 b78) b34 b33 b62 b48 b36
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b49 : v 49 := u9x0 (d12473 v h) b90 (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b57 : ¬ v 57 := u4x0 (d11625 v h) b90 b29 b36
  have b50 : ¬ v 50 := u4x3 (d11727 v h) (neg2 b64) b62 (neg2 b78)
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d12475 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 61 ∨ ¬ v 49 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : v 90 := u8x0 (d12474 v h) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b47 : v 47 := u4x1 h.g42.c7566 (neg2 b70) b33 (neg2 b82)
  have b77 : ¬ v 77 := u11x0 (d12468 v h) b61 b68 (neg2 b82) (neg2 b41) (neg2 b78) b34 b33 b62 b48 b36
  have b85 : ¬ v 85 := u5x4 h.g31.c5090 (neg2 b69) b36 b77 (neg2 b78)
  have b5 : v 5 := u4x0 h.g38.c7105 b33 (neg2 b82) b85
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  exact u5x5 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b61 b42

theorem d12476 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 49 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u8x0 (d12474 v h) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b82 : ¬ v 82 := u10x0 (d12475 v h) b61 (neg2 b49) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b85 : ¬ v 85 := u5x4 h.g31.c5090 (neg2 b69) b36 b77 (neg2 b78)
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b7 : v 7 := u4x0 h.g45.c8063 b71 b42 (neg2 b91)
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b55 : v 55 := u13x0 (d12463 v h) b61 (neg2 b43) b85 (neg2 b91) b54 (neg2 b78) b34 b33 b62 (neg2 b35) b48 b42
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b47 : v 47 := u4x1 h.g40.c7374 (neg2 b63) b33 b83
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  exact u5x5 h.g39.c7211 (neg2 b57) b5 b33 b83 (neg2 b89)

theorem d12477 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 89 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  exact u4x4 (d11569 v h) (neg2 b64) b62 (neg2 b78) b55

theorem d12478 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b90 : v 90 := u8x0 (d12474 v h) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b61 : v 61 := u9x0 (d12476 v h) (neg2 b49) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b89 : ¬ v 89 := u4x3 h.g40.c7319 (neg2 b61) b33 b83
  have b29 : v 29 := u7x0 (d12477 v h) b89 (neg2 b78) b34 b33 b62 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b77 : v 77 := u5x2 h.g31.c5091 (neg2 b69) b36 (neg2 b78) b43
  have b55 : v 55 := u5x2 h.g25.c4310 (neg2 b78) b43 b48 (neg2 b70)
  exact u4x4 h.g47.c8314 (neg2 b55) b42 (neg2 b77) b89

theorem d12479 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 6 ∨ ¬ v 82 ∨ ¬ v 7 ∨ ¬ v 75 ∨ v 68 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b21 : v 21 := u4x3 h.g11.c2136 (neg2 b82) b19 b62
  have b20 : v 20 := u4x2 h.g11.c1951 (neg2 b75) b19 b68
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d12480 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 82 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 75 ∨ v 56 ∨ v 68 ∨ ¬ v 90 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : v 19 := u7x0 (d12479 v h) (neg2 b6) (neg2 b82) (neg2 b7) (neg2 b75) b68 b62
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g12.c2340 (neg2 b90) b20 b56 b21

theorem d12481 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 76 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 56 ∨ v 68 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b12 : v 12 := u4x2 h.g9.c1330 (neg2 b76) b13 b68
  have b14 : v 14 := u4x3 h.g10.c1692 (neg2 b90) b13 b56
  exact u4x4 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7) (neg2 b14)

theorem d12482 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 19 ∨ v 64 ∨ v 50 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 43 ∨ v 56 ∨ ¬ v 47 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u7x2 (d12105 v h) (neg2 b19) (neg2 b26) b56 (neg2 b5) (neg2 b90) (neg2 b7)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d12483 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 13 ∨ v 50 ∨ ¬ v 82 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 91 ∨ ¬ v 75 ∨ v 56 ∨ ¬ v 47 ∨ v 68 ∨ ¬ v 90 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u9x0 (d12480 v h) (neg2 b82) (neg2 b7) (neg2 b5) (neg2 b75) b56 b68 (neg2 b90) b62
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : v 20 := u4x3 h.g12.c2367 (neg2 b91) b21 b56
  have b12 : ¬ v 12 := u4x0 h.g1.c145 (neg2 b19) (neg2 b13) (neg2 b20)
  have b14 : v 14 := u4x3 h.g9.c1488 (neg2 b82) b12 b62
  have b26 : ¬ v 26 := u10x0 (d12482 v h) (neg2 b19) b64 b50 (neg2 b7) (neg2 b5) (neg2 b43) b56 (neg2 b47) (neg2 b90)
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b27 : v 27 := u4x2 h.g13.c2599 (neg2 b75) b26 b68
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d12484 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 82 ∨ ¬ v 75 ∨ v 68 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b27 : v 27 := u4x2 h.g13.c2599 (neg2 b75) b26 b68
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d12485 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : v 90 := u8x0 (d12474 v h) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b49 : ¬ v 49 := u8x0 (d12478 v h) (neg2 b69) (neg2 b78) b34 b33 b62 b48 b36
  have b47 : v 47 := u4x0 (d10375 v h) b49 b48 (neg2 b70)
  have b55 : v 55 := u5x2 h.g26.c4472 (neg2 b84) b49 b48 (neg2 b70)
  have b56 : ¬ v 56 := u5x2 h.g26.c4481 (neg2 b84) b49 b48 (neg2 b70)
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b5 : v 5 := u4x1 h.g5.c652 (neg2 b75) (neg2 b57) b68
  have b7 : v 7 := u4x1 h.g8.c1068 (neg2 b91) b56 (neg2 b57)
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b76 : v 76 := u5x2 h.g49.c8519 (neg2 b63) b49 (neg2 b84) (neg2 b91)
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b6 : ¬ v 6 := u9x0 (d12480 v h) (neg2 b82) (neg2 b7) (neg2 b5) (neg2 b75) b56 b68 (neg2 b90) b62
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b13 : v 13 := u7x0 (d12481 v h) (neg2 b76) (neg2 b7) (neg2 b5) b56 b68 (neg2 b90)
  have b19 : ¬ v 19 := u14x0 (d12483 v h) (neg2 b13) b50 (neg2 b82) (neg2 b7) (neg2 b5) (neg2 b43) (neg2 b91) (neg2 b75) b56 (neg2 b47) b68 (neg2 b90) b62
  have b21 : v 21 := u4x3 h.g11.c2136 (neg2 b82) b19 b62
  have b20 : v 20 := u4x2 h.g11.c1951 (neg2 b75) b19 b68
  have b14 : ¬ v 14 := u4x2 h.g1.c147 (neg2 b13) (neg2 b20) (neg2 b21)
  have b12 : v 12 := u4x1 h.g9.c1488 (neg2 b82) b62 b14
  have b26 : v 26 := u7x0 (d12484 v h) (neg2 b20) (neg2 b21) (neg2 b82) (neg2 b75) b68 b62
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u4x3 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b13)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d12486 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 84 ∨ ¬ v 29 ∨ v 69 ∨ ¬ v 78 ∨ v 62 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u4x1 h.g11.c2190 (neg2 b84) b19 b62
  have b15 : v 15 := u5x1 h.g11.c2026 (neg2 b78) b19 b62 b69
  exact u4x4 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21) (neg2 b35)

theorem d12487 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : ¬ v 69 := u7x0 (d12485 v h) (neg2 b78) b34 b33 b62 b48 b36
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b29 : v 29 := u5x1 h.g16.c3166 (neg2 b78) b33 b34 b69
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b50 : ¬ v 50 := u4x3 (d11574 v h) b62 (neg2 b78) b69
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b90 : v 90 := u6x3 (d12464 v h) (neg2 b57) (neg2 b43) b54 b48 b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b7 : v 7 := u5x1 h.g48.c8355 (neg2 b57) b76 b83 b49
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b91 : ¬ v 91 := u4x0 h.g22.c3990 b42 (neg2 b55) b63
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b19 : v 19 := u7x0 (d12486 v h) (neg2 b84) (neg2 b29) b69 (neg2 b78) b62 (neg2 b35)
  have b26 : ¬ v 26 := u10x0 (d12482 v h) (neg2 b19) b64 b50 (neg2 b7) (neg2 b5) (neg2 b43) b56 (neg2 b47) (neg2 b90)
  have b22 : v 22 := u5x1 h.g13.c2674 (neg2 b78) b26 b62 b69
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d12488 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b69 : ¬ v 69 := u7x0 (d12485 v h) (neg2 b78) b34 b33 b62 b48 b36
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b50 : ¬ v 50 := u4x3 (d11574 v h) b62 (neg2 b78) b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b29 : v 29 := u5x1 h.g16.c3166 (neg2 b78) b33 b34 b69
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b49 : v 49 := u7x0 (d12487 v h) (neg2 b78) b34 b33 b62 b48 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b47 : v 47 := u5x2 h.g25.c4321 (neg2 b78) b43 b62 b69
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b77 : v 77 := u4x3 (d11590 v h) (neg2 b64) b36 b43
  exact u5x5 h.g5.c689 (neg2 b77) b7 b54 (neg2 b57) (neg2 b64)

theorem d12489 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 43 ∨ v 69 ∨ ¬ v 6 ∨ v 34 ∨ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b90 : ¬ v 90 := u4x0 h.g18.c3491 b34 b33 (neg2 b68)
  have b40 : v 40 := u5x0 (d10938 v h) b90 b33 (neg2 b75) b42
  have b5 : v 5 := u5x1 h.g39.c7210 (neg2 b57) b33 b83 b90
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12490 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 55 ∨ v 43 ∨ v 82 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b78 : ¬ v 78 := u6x0 (d12488 v h) b34 b33 b62 b48 b36
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b32 : v 32 := u4x0 h.g16.c3140 b33 b34 (neg2 b68)
  have b85 : ¬ v 85 := u4x2 (d11564 v h) (neg2 b57) b56 b70
  have b4 : ¬ v 4 := u5x1 (d9003 v h) b55 (neg2 b32) b62 (neg2 b84)
  exact u4x4 h.g34.c6436 b4 b71 b78 b85

theorem d12491 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 55 ∨ v 71 ∨ ¬ v 49 ∨ v 78 ∨ v 34 ∨ v 33 ∨ v 62 ∨ ¬ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b32 : v 32 := u4x0 h.g16.c3140 b33 b34 (neg2 b68)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b4 : ¬ v 4 := u5x1 (d9003 v h) b55 (neg2 b32) b62 (neg2 b84)
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d12492 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 29 ∨ v 69 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b78 : ¬ v 78 := u6x0 (d12488 v h) b34 b33 b62 b48 b36
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b55 : ¬ v 55 := u8x0 (d12489 v h) b43 b69 (neg2 b6) b34 b33 b48 b36
  have b57 : ¬ v 57 := u9x0 (d12490 v h) b55 b43 b82 b34 b33 b62 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b68 : ¬ v 68 := u10x0 (d12491 v h) b55 b71 (neg2 b49) b78 b34 b33 b62 (neg2 b35) b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b85 : ¬ v 85 := u5x0 h.g21.c3819 b36 b56 b63 b42
  have b5 : v 5 := u4x0 h.g38.c7084 b71 b78 b85
  have b7 : v 7 := u4x0 h.g45.c8056 b71 b78 b85
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d12493 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 5 ∨ v 76 ∨ v 69 ∨ ¬ v 6 ∨ v 34 ∨ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b26 : v 26 := u4x1 h.g13.c2593 (neg2 b75) b61 b68
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d12494 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 69 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b78 : ¬ v 78 := u6x0 (d12488 v h) b34 b33 b62 b48 b36
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b85 : ¬ v 85 := u5x0 h.g21.c3819 b36 b56 b63 b42
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b84 : v 84 := u9x0 (d12493 v h) (neg2 b5) b76 b69 (neg2 b6) b34 b33 b48 b36
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b7 : v 7 := u5x1 h.g48.c8355 (neg2 b57) b76 b83 b49
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b2 : v 2 := u4x0 h.g31.c5140 b71 b78 b85
  have b30 : ¬ v 30 := u4x1 h.g0.c74 (neg2 b2) (neg2 b7) (neg2 b35)
  have b37 : ¬ v 37 := u4x1 h.g0.c94 (neg2 b2) (neg2 b6) (neg2 b41)
  exact u4x4 h.g32.c5380 (neg2 b55) b37 b30 b89

theorem d12495 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u6x0 (d12488 v h) b34 b33 b62 b48 b36
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b49 : v 49 := u7x0 (d12494 v h) b69 b34 b33 b62 b48 b36
  have b29 : ¬ v 29 := u8x1 (d12492 v h) (neg2 b49) b69 b34 b33 b62 b48 b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b91 : v 91 := u4x1 (d11709 v h) (neg2 b64) b36 b29
  have b41 : v 41 := u4x3 h.g22.c3987 (neg2 b91) b42 b56
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u4x1 h.g40.c7374 (neg2 b63) b33 b83
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  exact u5x5 h.g8.c1067 (neg2 b91) b7 b56 (neg2 b57) (neg2 b64)

theorem d12496 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 49 ∨ ¬ v 69 ∨ ¬ v 6 ∨ v 34 ∨ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u4x3 h.g41.c7542 (neg2 b69) b40 b33
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b77 : ¬ v 77 := u5x2 h.g48.c8369 (neg2 b57) b7 b42 (neg2 b91)
  have b56 : v 56 := u4x2 h.g8.c1068 (neg2 b91) b7 (neg2 b57)
  have b76 : v 76 := u5x2 h.g48.c8360 (neg2 b57) b7 b42 (neg2 b91)
  have b50 : ¬ v 50 := u4x2 h.g8.c1077 (neg2 b91) b7 (neg2 b57)
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b29 : v 29 := u4x0 h.g15.c3041 b50 b34 (neg2 b68)
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12497 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 49 ∨ ¬ v 69 ∨ v 78 ∨ v 34 ∨ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b5 : ¬ v 5 := u9x0 (d12496 v h) (neg2 b57) (neg2 b49) (neg2 b69) (neg2 b6) b34 b33 b48 b36
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b70 : v 70 := u4x3 (d11658 v h) (neg2 b57) b5 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b68 : ¬ v 68 := u5x4 h.g17.c3266 (neg2 b82) b33 (neg2 b54) b34
  exact u4x4 h.g5.c652 (neg2 b75) b5 (neg2 b57) b68

theorem d12498 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u6x0 (d12495 v h) b34 b33 b62 b48 b36
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b78 : ¬ v 78 := u6x0 (d12488 v h) b34 b33 b62 b48 b36
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u8x0 (d12497 v h) (neg2 b49) (neg2 b69) b78 b34 b33 b48 b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b47 : v 47 := u4x3 h.g38.c7104 b5 b33 b78
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b77 : v 77 := u4x2 h.g31.c5093 (neg2 b69) b36 (neg2 b85)
  have b75 : v 75 := u4x0 (d11719 v h) (neg2 b50) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b68 : ¬ v 68 := u10x0 (d12491 v h) b55 b71 (neg2 b49) b78 b34 b33 b62 (neg2 b35) b48
  have b7 : v 7 := u5x1 h.g47.c8179 (neg2 b50) (neg2 b77) b42 b89
  have b76 : v 76 := u6x2 (d12337 v h) b43 (neg2 b85) b5 b48 b36
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b90 : v 90 := u4x3 h.g40.c7318 (neg2 b61) b33 b83
  have b19 : v 19 := u7x0 (d12479 v h) (neg2 b6) (neg2 b82) (neg2 b7) (neg2 b75) b68 b62
  have b84 : v 84 := u6x1 (d12070 v h) (neg2 b90) b33 (neg2 b40) (neg2 b41) b34
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  exact u4x4 h.g11.c2172 (neg2 b84) b21 b55 b62

theorem d12499 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 49 ∨ ¬ v 69 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b77 : ¬ v 77 := u5x2 (d9286 v h) b49 b42 b36 (neg2 b85)
  exact u4x4 h.g31.c5093 (neg2 b69) b36 b77 (neg2 b85)

theorem d12500 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 7 ∨ v 68 ∨ ¬ v 82 ∨ v 56 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 33 ∨ v 62 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  exact u9x9 (d12480 v h) (neg2 b6) (neg2 b82) (neg2 b7) (neg2 b5) (neg2 b75) b56 b68 (neg2 b90) b62

theorem d12501 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b78 : ¬ v 78 := u6x0 (d12488 v h) b34 b33 b62 b48 b36
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b69 : v 69 := u6x0 (d12495 v h) b34 b33 b62 b48 b36
  have b41 : v 41 := u4x1 h.g45.c8028 (neg2 b69) b34 b48
  have b49 : ¬ v 49 := u6x0 (d12498 v h) b34 b33 b62 b48 b36
  have b85 : ¬ v 85 := u4x0 (d12499 v h) b49 (neg2 b69) b36
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b47 : v 47 := u4x3 h.g41.c7542 (neg2 b69) b40 b33
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b68 : ¬ v 68 := u5x4 h.g17.c3266 (neg2 b82) b33 (neg2 b54) b34
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b7 : v 7 := u4x1 h.g8.c1068 (neg2 b91) b56 (neg2 b57)
  have b75 : ¬ v 75 := u11x0 (d12500 v h) (neg2 b7) b68 (neg2 b82) b56 b40 (neg2 b5) (neg2 b6) b33 b62 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b71 : ¬ v 71 := u4x1 (d11629 v h) (neg2 b57) b90 b36
  have b2 : v 2 := u4x0 h.g31.c5140 b71 b78 b85
  have b30 : ¬ v 30 := u4x1 h.g0.c74 (neg2 b2) (neg2 b7) (neg2 b35)
  have b44 : ¬ v 44 := u4x1 h.g1.c114 (neg2 b2) (neg2 b5) (neg2 b47)
  exact u4x4 h.g32.c5592 (neg2 b63) b44 b30 b83

theorem d12502 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 77 ∨ ¬ v 71 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 49 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b43 : v 43 := u5x3 (d10984 v h) b42 b7 b36 b49
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b54 : v 54 := u4x2 (d11627 v h) (neg2 b57) (neg2 b71) b7
  have b50 : ¬ v 50 := u4x3 (d11628 v h) (neg2 b57) (neg2 b71) b7
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b91 : ¬ v 91 := u4x0 h.g8.c1068 b7 b56 (neg2 b57)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  have b61 : v 61 := u5x3 h.g20.c3648 (neg2 b71) b36 b40 b42
  have b29 : v 29 := u4x0 h.g15.c3055 b33 (neg2 b61) b64
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b31 : v 31 := u4x1 h.g33.c5995 (neg2 b54) b82 b89
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b74 : ¬ v 74 := u4x1 h.g35.c6453 b4 b39 b46
  have b81 : ¬ v 81 := u5x0 h.g26.c4392 b46 b55 b48 b49
  have b22 : v 22 := u4x0 h.g12.c2389 b50 (neg2 b60) b64
  exact u6x6 (d9509 v h) (neg2 b31) (neg2 b22) b74 (neg2 b29) (neg2 b43) b81

theorem d12503 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ v 49 ∨ v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8067 b7 b78 b49
  have b57 : ¬ v 57 := u10x0 (d12502 v h) b77 (neg2 b71) (neg2 b6) (neg2 b5) b49 b33 b62 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b83 : v 83 := u6x1 (d11794 v h) (neg2 b71) (neg2 b50) b33 b7 b36
  exact u5x5 h.g26.c4440 (neg2 b83) b48 b55 b62 b49

theorem d12504 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 63 ∨ ¬ v 71 ∨ v 6 ∨ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  exact u4x4 h.g18.c3458 (neg2 b89) b33 b63 (neg2 b68)

theorem d12505 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 68 ∨ ¬ v 70 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 71 ∨ ¬ v 5 ∨ v 49 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b83 : ¬ v 83 := u5x0 h.g26.c4440 b48 b55 b62 b49
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b61 : ¬ v 61 := u4x0 h.g40.c7319 b33 b83 (neg2 b89)
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b14 : v 14 := u4x0 h.g46.c8100 (neg2 b77) b42 b49
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  have b22 : v 22 := u5x1 h.g12.c2485 (neg2 b71) b26 b61 b68
  have b8 : v 8 := u5x1 h.g9.c1189 (neg2 b71) b12 b61 b68
  exact u4x4 h.g1.c153 (neg2 b8) (neg2 b22) (neg2 b14) (neg2 b28)

theorem d12506 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 7 ∨ v 63 ∨ ¬ v 71 ∨ ¬ v 5 ∨ v 49 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : v 70 := u4x3 h.g18.c3457 (neg2 b89) b33 b63
  have b68 : ¬ v 68 := u4x3 h.g18.c3458 (neg2 b89) b33 b63
  have b55 : v 55 := u12x0 (d12505 v h) b68 (neg2 b70) (neg2 b89) (neg2 b7) (neg2 b71) (neg2 b5) b49 b33 b62 b48 b42
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  exact u5x5 h.g40.c7310 (neg2 b61) b33 (neg2 b75) b83 (neg2 b89)

theorem d12507 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 5 ∨ v 85 ∨ v 49 ∨ v 78 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b47 : v 47 := u5x1 h.g24.c4239 (neg2 b75) (neg2 b56) b48 b49
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d12508 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 84 ∨ v 89 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 5 ∨ v 85 ∨ v 49 ∨ v 78 ∨ ¬ v 34 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : v 7 := u5x1 h.g48.c8361 (neg2 b57) b76 b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b54 : v 54 := u4x3 (d11645 v h) (neg2 b57) (neg2 b71) b68
  have b29 : v 29 := u4x1 h.g28.c4705 (neg2 b54) b36 b89
  have b56 : ¬ v 56 := u9x0 (d12507 v h) (neg2 b29) (neg2 b43) (neg2 b5) b85 b49 b78 b48 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b77 : v 77 := u5x2 h.g45.c8029 (neg2 b70) b48 b84 b91
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b34) (neg2 b28) (neg2 b35)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  exact u5x5 h.g12.c2491 (neg2 b71) b22 b26 b27 b68

theorem d12509 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 49 ∨ v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b6 : ¬ v 6 := u8x0 (d12503 v h) (neg2 b5) b49 b78 b33 b62 b48 b36
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b50 : ¬ v 50 := u6x0 (d12504 v h) b63 (neg2 b71) b6 b33 b36
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b7 : v 7 := u5x1 h.g48.c8361 (neg2 b57) b76 b42 b49
  have b89 : ¬ v 89 := u10x0 (d12506 v h) (neg2 b7) b63 (neg2 b71) (neg2 b5) b49 b33 b62 b48 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b68 : v 68 := u12x0 (d12508 v h) b84 b89 (neg2 b57) b6 (neg2 b5) b85 b49 b78 (neg2 b34) b48 b36
  have b47 : v 47 := u4x3 h.g41.c7509 (neg2 b68) b33 b84
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  have b40 : v 40 := u4x2 h.g22.c3999 (neg2 b91) b42 b63
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b4 : ¬ v 4 := u7x0 (d10949 v h) (neg2 b47) (neg2 b40) (neg2 b35) (neg2 b56) (neg2 b7) (neg2 b5)
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  have b31 : ¬ v 31 := u4x0 h.g3.c411 (neg2 b45) (neg2 b32) (neg2 b46)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d12510 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : v 85 := u7x0 (d12509 v h) b49 b78 b33 b62 b48 b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b7 : v 7 := u4x0 h.g45.c8064 b71 b42 b49
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d12511 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 85 ∨ v 7 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b56 : v 56 := u4x2 (d11563 v h) (neg2 b57) (neg2 b85) b7
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  exact u4x4 h.g17.c3269 (neg2 b82) b33 b62 (neg2 b68)

theorem d12512 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ ¬ v 85 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b56 : v 56 := u5x2 h.g21.c3825 (neg2 b85) b36 b41 b42
  exact u4x4 h.g44.c7857 (neg2 b56) b48 (neg2 b76) b41

theorem d12513 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 6 ∨ v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b49 : v 49 := u6x0 (d12510 v h) b78 b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b57 : ¬ v 57 := u7x0 (d12511 v h) (neg2 b85) b7 b33 b62 b48 b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b84 : ¬ v 84 := u4x0 h.g7.c885 b7 (neg2 b50) b62
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b41 : v 41 := u5x0 (d12512 v h) (neg2 b76) (neg2 b85) b48 b36
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b82 : ¬ v 82 := u4x0 h.g6.c840 b5 b62 b7
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g0.c80 (neg2 b32) (neg2 b6) (neg2 b34)
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d12514 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 76 ∨ ¬ v 90 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b56 : ¬ v 56 := u4x0 h.g44.c7857 b48 (neg2 b76) b41
  exact u4x4 h.g22.c3960 (neg2 b90) b41 b56 b42

theorem d12515 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 29 ∨ ¬ v 71 ∨ v 7 ∨ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b61 : v 61 := u5x3 h.g20.c3648 (neg2 b71) b36 b40 b42
  have b54 : v 54 := u4x2 (d11627 v h) (neg2 b57) (neg2 b71) b7
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  exact u4x4 h.g28.c4705 (neg2 b54) b29 b36 b89

theorem d12516 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u6x0 (d12510 v h) b78 b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b71 : v 71 := u7x0 (d12513 v h) (neg2 b6) b78 b33 b62 b48 b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8065 b7 b78 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b40 : v 40 := u6x0 (d12515 v h) b29 (neg2 b71) b7 b33 b36
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b83 : v 83 := u6x1 (d11794 v h) (neg2 b71) (neg2 b50) b33 b7 b36
  exact u4x4 h.g26.c4444 (neg2 b83) b48 b55 b69

theorem d12517 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u6x0 (d12510 v h) b78 b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : ¬ v 6 := u6x0 (d12516 v h) b78 b33 b62 b48 b36
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b50 : ¬ v 50 := u4x0 (d11701 v h) (neg2 b71) b6 b7
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b40 : v 40 := u6x0 (d12515 v h) b29 (neg2 b71) b7 b33 b36
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b91 : ¬ v 91 := u5x4 h.g48.c8360 (neg2 b57) b7 b76 b42
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b64 : ¬ v 64 := u4x0 (d11709 v h) b91 b36 b29
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b26 : v 26 := u4x1 h.g13.c2593 (neg2 b75) b61 b68
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d12518 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 49 ∨ v 78 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d12519 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 57 ∨ ¬ v 41 ∨ v 46 ∨ v 85 ∨ v 76 ∨ v 78 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b32 : v 32 := u4x1 h.g35.c6454 b4 b78 b85
  have b39 : v 39 := u5x3 h.g36.c6714 (neg2 b57) b4 b76 b46
  exact u4x4 h.g3.c395 (neg2 b32) (neg2 b39) (neg2 b34) (neg2 b41)

theorem d12520 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 41 ∨ ¬ v 40 ∨ v 70 ∨ v 46 ∨ ¬ v 7 ∨ ¬ v 5 ∨ v 76 ∨ ¬ v 71 ∨ v 6 ∨ v 78 ∨ ¬ v 34 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b4 : v 4 := u8x0 (d12519 v h) (neg2 b57) (neg2 b41) b46 b85 b76 b78 (neg2 b34)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b39 : ¬ v 39 := u4x1 h.g0.c100 (neg2 b4) (neg2 b5) (neg2 b40)
  exact u4x4 h.g36.c6705 (neg2 b56) b46 b32 b39

theorem d12521 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b49 : v 49 := u6x0 (d12510 v h) b78 b33 b62 b48 b36
  have b6 : ¬ v 6 := u6x0 (d12516 v h) b78 b33 b62 b48 b36
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b5 : v 5 := u4x0 h.g38.c7102 b33 b78 b85
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b7 : v 7 := u6x0 (d12517 v h) b78 b33 b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b46 : ¬ v 46 := u6x0 (d12518 v h) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)
  have b70 : ¬ v 70 := u4x3 h.g24.c4112 b46 b47 b48
  have b57 : v 57 := u9x0 (d10853 v h) b62 b47 b33 b6 b29 b36 b42 b70
  have b41 : v 41 := u7x0 (d11057 v h) b29 b85 b42 b36 b6 b70
  have b40 : ¬ v 40 := u14x2 (d12520 v h) (neg2 b57) (neg2 b41) b70 b46 (neg2 b7) (neg2 b5) b76 (neg2 b71) b6 b78 (neg2 b34) (neg2 b35) b36
  have b61 : v 61 := u5x3 h.g20.c3648 (neg2 b71) b36 b40 b42
  exact u4x4 h.g40.c7326 (neg2 b61) b33 b40 b47

theorem d12522 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 75 ∨ v 76 ∨ ¬ v 90 ∨ v 47 ∨ ¬ v 89 ∨ ¬ v 57 ∨ ¬ v 54 ∨ v 6 ∨ v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b63 : v 63 := u5x3 h.g18.c3448 (neg2 b89) b33 (neg2 b54) b70
  have b56 : v 56 := u5x2 h.g8.c1039 (neg2 b90) b6 (neg2 b57) b70
  have b82 : ¬ v 82 := u4x3 h.g40.c7359 (neg2 b63) b47 b76
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d12523 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 71 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  have b68 : ¬ v 68 := u5x4 h.g16.c3161 (neg2 b78) b29 b33 b62
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b50 : ¬ v 50 := u4x2 (d11683 v h) (neg2 b71) b68 b6
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b5 : v 5 := u4x3 (d11668 v h) (neg2 b71) b68 b6
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b70 : v 70 := u11x0 (d12522 v h) b75 b76 (neg2 b90) b47 (neg2 b89) (neg2 b57) (neg2 b54) b6 b33 b48
  have b82 : ¬ v 82 := u5x0 h.g26.c4418 b47 b55 b48 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g26.c4445 b48 b55 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  exact u4x4 h.g22.c3981 (neg2 b91) b42 b56 b63

theorem d12524 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 90 ∨ ¬ v 57 ∨ v 49 ∨ v 6 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b70 : ¬ v 70 := u4x3 (d10375 v h) b47 b49 b48
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  exact u5x5 h.g8.c1039 (neg2 b90) b6 b56 (neg2 b57) b70

theorem d12525 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 63 ∨ ¬ v 47 ∨ ¬ v 90 ∨ v 6 ∨ ¬ v 71 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 33 ∨ v 62 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b5 : v 5 := u4x2 h.g8.c1060 (neg2 b90) b6 b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b69 : v 69 := u4x2 (d11570 v h) b62 b55 (neg2 b78)
  have b19 : ¬ v 19 := u7x0 (d12470 v h) b55 (neg2 b47) (neg2 b5) (neg2 b43) (neg2 b78) b62
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b21 : v 21 := u5x1 h.g12.c2377 (neg2 b91) b19 b63 b70
  have b20 : v 20 := u5x1 h.g12.c2350 (neg2 b90) b19 b63 b70
  exact u4x4 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b21) (neg2 b35)

theorem d12526 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 70 ∨ v 63 ∨ ¬ v 90 ∨ v 49 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b69 : v 69 := u4x2 (d11570 v h) b62 b55 (neg2 b78)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b77 : v 77 := u5x2 h.g45.c8030 (neg2 b70) b48 b84 (neg2 b90)
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  exact u5x5 h.g47.c8341 (neg2 b56) b49 (neg2 b77) b42 b89

theorem d12527 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 71 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u7x0 (d12523 v h) (neg2 b7) (neg2 b71) b33 b62 b48 b36
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b47 : v 47 := u7x0 (d12524 v h) (neg2 b90) (neg2 b57) b49 b6 b48 b42
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b70 : v 70 := u12x0 (d12525 v h) b63 (neg2 b47) (neg2 b90) b6 (neg2 b71) (neg2 b78) (neg2 b34) b33 b62 (neg2 b35) b36
  have b89 : v 89 := u10x0 (d12526 v h) (neg2 b70) b63 (neg2 b90) b49 (neg2 b71) (neg2 b78) b62 b48 b36
  have b5 : ¬ v 5 := u10x4 (d12506 v h) (neg2 b89) (neg2 b7) b63 (neg2 b71) b49 b33 b62 b48 b36
  have b68 : ¬ v 68 := u4x3 h.g18.c3458 (neg2 b89) b33 b63
  exact u4x4 (d11634 v h) (neg2 b57) (neg2 b71) b68 b5

theorem d12528 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 71 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u7x0 (d12523 v h) (neg2 b7) (neg2 b71) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b63 : v 63 := u8x0 (d12527 v h) (neg2 b57) (neg2 b7) (neg2 b71) b33 b62 b48 b36
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b84 : v 84 := u4x3 h.g45.c8040 (neg2 b70) b48 (neg2 b76)
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  exact u5x5 h.g40.c7310 (neg2 b61) b33 (neg2 b75) b83 (neg2 b89)

theorem d12529 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 71 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b49 : ¬ v 49 := u7x0 (d12523 v h) (neg2 b7) (neg2 b71) b33 b62 b48 b36
  have b57 : ¬ v 57 := u7x0 (d12528 v h) (neg2 b7) (neg2 b71) b33 b62 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b89 : v 89 := u4x2 (d11733 v h) (neg2 b71) (neg2 b50) (neg2 b78)
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  exact u4x4 h.g41.c7508 (neg2 b68) b33 b84 (neg2 b89)

theorem d12530 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : ¬ v 7 := u6x0 (d12529 v h) (neg2 b71) b33 b62 b48 b36
  have b55 : v 55 := u4x3 (d11571 v h) b62 (neg2 b78) b7
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  have b83 : v 83 := u4x2 h.g40.c7319 (neg2 b61) b33 (neg2 b89)
  have b70 : v 70 := u4x3 h.g18.c3460 (neg2 b89) b33 (neg2 b61)
  exact u4x4 h.g45.c8034 (neg2 b70) b48 b77 (neg2 b83)

theorem d12531 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  exact u7x7 (d12511 v h) (neg2 b57) (neg2 b85) b7 b33 b62 b48 b36

theorem d12532 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 50 ∨ ¬ v 57 ∨ ¬ v 85 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u6x1 (d12359 v h) (neg2 b85) b33 (neg2 b57) b48 b36
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : v 5 := u5x1 h.g39.c7211 (neg2 b57) b33 b83 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7319 b33 b83 (neg2 b89)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b69 : ¬ v 69 := u4x2 (d12499 v h) (neg2 b85) b49 b36
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b70 : v 70 := u4x2 (d11566 v h) b56 b6 (neg2 b85)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b84 : v 84 := u4x3 h.g45.c8040 (neg2 b70) b48 (neg2 b76)
  have b40 : v 40 := u4x1 h.g21.c3756 (neg2 b75) b61 b42
  have b19 : v 19 := u7x0 (d12486 v h) (neg2 b84) (neg2 b29) b69 (neg2 b78) b62 (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d12533 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 50 ∨ ¬ v 57 ∨ ¬ v 85 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u8x0 (d12532 v h) b50 (neg2 b57) (neg2 b85) b33 b62 b48 b36
  have b47 : v 47 := u6x1 (d12359 v h) (neg2 b85) b33 (neg2 b57) b48 b36
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b69 : ¬ v 69 := u5x0 h.g31.c5090 b36 b77 (neg2 b78) (neg2 b85)
  have b64 : ¬ v 64 := u4x1 (d11588 v h) (neg2 b85) b36 b77
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d12534 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 57 ∨ ¬ v 85 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b89 : ¬ v 89 := u8x0 (d12532 v h) b50 (neg2 b57) (neg2 b85) b33 b62 b48 b36
  have b77 : v 77 := u8x0 (d12533 v h) b50 (neg2 b57) (neg2 b85) b33 b62 b48 b36
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  have b49 : v 49 := u5x0 (d9286 v h) b42 (neg2 b77) b36 (neg2 b85)
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d12535 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 85 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b50 : v 50 := u7x0 (d12534 v h) (neg2 b57) (neg2 b85) b33 b62 b48 b36
  have b68 : v 68 := u5x4 h.g5.c670 (neg2 b76) b6 (neg2 b50) (neg2 b57)
  have b82 : v 82 := u5x3 h.g43.c7689 (neg2 b50) b6 (neg2 b76) b48
  exact u4x4 h.g17.c3269 (neg2 b82) b33 b62 (neg2 b68)

theorem d12536 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b57 : ¬ v 57 := u6x0 (d12535 v h) (neg2 b85) b33 b62 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b69 : v 69 := u4x2 (d11574 v h) b62 (neg2 b78) (neg2 b50)
  have b70 : v 70 := u4x3 (d11662 v h) (neg2 b50) b6 (neg2 b85)
  have b43 : v 43 := u5x1 h.g25.c4310 (neg2 b78) b55 b48 (neg2 b70)
  have b49 : v 49 := u4x1 (d12499 v h) (neg2 b85) (neg2 b69) b36
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12537 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 29 ∨ ¬ v 69 ∨ v 64 ∨ v 55 ∨ ¬ v 50 ∨ v 85 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u5x4 h.g25.c4310 (neg2 b78) b43 b55 b48
  have b47 : v 47 := u4x1 h.g23.c4030 b43 b48 b64
  have b77 : v 77 := u5x2 h.g31.c5091 (neg2 b69) b36 (neg2 b78) b43
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b89 : ¬ v 89 := u5x0 h.g8.c1024 b5 (neg2 b50) b6 b70
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b54 : v 54 := u4x2 h.g21.c3792 (neg2 b77) b42 b61
  have b32 : v 32 := u4x1 h.g35.c6643 (neg2 b54) b82 b89
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  exact u4x4 h.g34.c6444 b4 b71 b39 b46

theorem d12539 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 47 ∨ v 49 ∨ ¬ v 40 ∨ v 85 ∨ v 71 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b3 : v 3 := u4x0 h.g33.c5794 b71 b38 b85
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  exact u4x4 h.g1.c117 (neg2 b3) (neg2 b45) (neg2 b4) (neg2 b46)

theorem d12541 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 50 ∨ v 6 ∨ v 33 ∨ v 62 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b82 : v 82 := u5x3 h.g43.c7689 (neg2 b50) b6 (neg2 b76) b48
  exact u4x4 h.g17.c3269 (neg2 b82) b33 b62 (neg2 b68)

theorem d12543 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 49 ∨ ¬ v 29 ∨ v 64 ∨ v 57 ∨ ¬ v 35 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b26 : v 26 := u4x1 h.g12.c2404 b22 b57 b64
  have b19 : v 19 := u4x1 h.g10.c1756 b15 b57 b64
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d12544 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u5x0 (d12536 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b64 : ¬ v 64 := u4x0 (d11727 v h) b62 (neg2 b78) (neg2 b50)
  have b69 : v 69 := u4x2 (d11574 v h) b62 (neg2 b78) (neg2 b50)
  have b29 : v 29 := u4x0 h.g15.c3052 b33 b57 b64
  have b49 : ¬ v 49 := u14x0 (d12537 v h) (neg2 b29) (neg2 b69) b64 b55 (neg2 b50) b85 (neg2 b7) b71 (neg2 b78) (neg2 b34) b33 b48 b36
  have b76 : ¬ v 76 := u6x0 (d12541 v h) (neg2 b50) b6 b33 b62 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b77 : ¬ v 77 := u7x0 (d12543 v h) b49 (neg2 b29) b64 b57 (neg2 b35) b42
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b47 : v 47 := u5x1 h.g24.c4239 (neg2 b75) (neg2 b56) b48 b49
  exact u7x7 (d12539 v h) (neg2 b56) (neg2 b47) b49 (neg2 b40) b85 b71 b48

theorem d12545 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 63 ∨ v 49 ∨ ¬ v 69 ∨ v 64 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b27 : ¬ v 27 := u4x0 h.g3.c336 (neg2 b34) (neg2 b28) (neg2 b35)
  have b20 : ¬ v 20 := u4x0 h.g2.c273 (neg2 b34) (neg2 b21) (neg2 b35)
  have b29 : v 29 := u5x2 h.g31.c5107 (neg2 b69) b36 (neg2 b78) b91
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b26 : v 26 := u4x1 h.g12.c2410 b22 b27 b64
  have b19 : v 19 := u4x1 h.g10.c1762 b15 b20 b64
  exact u4x4 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21) (neg2 b28)

theorem d12546 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 50 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b57 : v 57 := u5x0 (d12544 v h) b33 b62 b48 b36
  have b76 : ¬ v 76 := u6x0 (d12541 v h) (neg2 b50) b6 b33 b62 b48
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b70 : v 70 := u4x3 h.g8.c1051 (neg2 b90) b6 (neg2 b50)
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b69 : v 69 := u4x2 (d11574 v h) b62 (neg2 b78) (neg2 b50)
  have b64 : ¬ v 64 := u4x0 (d11727 v h) b62 (neg2 b78) (neg2 b50)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b77 : ¬ v 77 := u9x0 (d12545 v h) b63 b49 (neg2 b69) b64 (neg2 b78) (neg2 b34) b48 b36
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b55 : ¬ v 55 := u5x2 h.g22.c3989 (neg2 b91) b42 b63 (neg2 b69)
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d12547 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u5x0 (d12544 v h) b33 b62 b48 b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b76 : ¬ v 76 := u6x0 (d12541 v h) (neg2 b50) b6 b33 b62 b48
  have b43 : v 43 := u4x2 (d11640 v h) (neg2 b57) b76 b36
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b47 : v 47 := u5x2 (d12370 v h) (neg2 b50) (neg2 b90) b6 b48
  have b49 : v 49 := u6x0 (d12546 v h) (neg2 b50) b33 b62 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  exact u5x5 h.g39.c7193 (neg2 b57) b5 b76 b83 (neg2 b89)

theorem d12548 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 91 ∨ v 68 ∨ v 76 ∨ ¬ v 49 ∨ v 85 ∨ v 6 ∨ ¬ v 7 ∨ v 71 ∨ v 33 ∨ ¬ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b75 : ¬ v 75 := u4x0 h.g5.c655 b5 b6 b68
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d12549 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 49 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b57 : v 57 := u5x0 (d12544 v h) b33 b62 b48 b36
  have b85 : ¬ v 85 := u5x0 (d12536 v h) b33 b62 b48 b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x2 (d11640 v h) (neg2 b57) b76 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  have b68 : ¬ v 68 := u5x4 h.g16.c3161 (neg2 b78) b29 b33 b62
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b47 : ¬ v 47 := u13x0 (d12548 v h) (neg2 b91) b68 b76 (neg2 b49) b85 b6 (neg2 b7) b71 b33 (neg2 b35) b48 b42
  have b5 : v 5 := u5x1 h.g39.c7194 (neg2 b57) b76 b83 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b26 : v 26 := u4x0 h.g39.c7188 b33 (neg2 b82) b47
  have b19 : v 19 := u4x0 h.g39.c7161 b33 (neg2 b82) b47
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b22 : v 22 := u5x1 h.g13.c2658 (neg2 b78) b55 b62 b28
  have b15 : v 15 := u5x1 h.g11.c2010 (neg2 b78) b55 b62 b21
  exact u4x4 h.g2.c235 (neg2 b15) (neg2 b22) (neg2 b19) (neg2 b26)

theorem d12550 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 76 ∨ ¬ v 49 ∨ v 6 ∨ ¬ v 7 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u4x2 h.g25.c4273 (neg2 b76) b48 b68
  have b5 : v 5 := u4x2 h.g5.c682 (neg2 b76) b6 b68
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d12551 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b50 : ¬ v 50 := u5x0 (d12547 v h) b33 b62 b48 b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b76 : v 76 := u6x0 (d12549 v h) (neg2 b49) b33 b62 b48 b36
  have b68 : v 68 := u6x0 (d12550 v h) (neg2 b76) (neg2 b49) b6 (neg2 b7) b48
  have b29 : v 29 := u5x1 h.g16.c3161 (neg2 b78) b33 b62 (neg2 b68)
  have b82 : ¬ v 82 := u4x0 h.g17.c3269 b33 b62 (neg2 b68)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b55 : v 55 := u4x3 (d11569 v h) (neg2 b64) b62 (neg2 b78)
  have b77 : v 77 := u4x3 (d11590 v h) (neg2 b64) b36 b43
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  exact u4x4 h.g21.c3801 (neg2 b77) b42 (neg2 b55) b61

theorem d12554 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 68 ∨ ¬ v 54 ∨ v 85 ∨ ¬ v 7 ∨ v 71 ∨ v 62 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u4x0 h.g33.c5791 b71 (neg2 b80) b85
  have b31 : v 31 := u5x1 h.g16.c3206 (neg2 b80) (neg2 b54) b62 (neg2 b68)
  exact u4x4 h.g0.c78 (neg2 b3) (neg2 b31) (neg2 b7) (neg2 b35)

theorem d12555 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 75 ∨ v 21 ∨ ¬ v 20 ∨ v 83 ∨ ¬ v 41 ∨ v 33 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b40 : v 40 := u5x0 (d10938 v h) b90 b33 (neg2 b75) b42
  have b19 : ¬ v 19 := u4x0 h.g2.c292 (neg2 b40) (neg2 b20) (neg2 b41)
  exact u4x4 h.g11.c1947 (neg2 b75) b19 b61 b21

theorem d12556 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 29 ∨ ¬ v 76 ∨ v 49 ∨ v 50 ∨ v 85 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b80 : ¬ v 80 := u8x0 (d12554 v h) (neg2 b68) (neg2 b54) b85 (neg2 b7) b71 b62 (neg2 b35)
  have b20 : v 20 := u4x0 h.g42.c7635 (neg2 b76) b80 b48
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b52 : ¬ v 52 := u5x2 h.g11.c2019 (neg2 b78) b15 b62 b21
  have b59 : ¬ v 59 := u4x2 h.g10.c1743 b15 b50 b21
  have b45 : v 45 := u4x0 h.g23.c4068 b52 b48 b49
  have b31 : v 31 := u4x0 h.g15.c3089 b52 b59 (neg2 b68)
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d12557 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 68 ∨ ¬ v 29 ∨ ¬ v 76 ∨ ¬ v 43 ∨ v 49 ∨ v 83 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 33 ∨ v 62 ∨ ¬ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b5 : v 5 := u4x2 h.g5.c682 (neg2 b76) b6 b68
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b21 : ¬ v 21 := u4x2 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b55 : v 55 := u5x2 h.g11.c2010 (neg2 b78) b15 b62 b21
  have b19 : v 19 := u5x2 h.g11.c2028 (neg2 b78) b15 b62 b21
  have b52 : ¬ v 52 := u5x2 h.g11.c2019 (neg2 b78) b15 b62 b21
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b40 : ¬ v 40 := u4x1 h.g2.c292 (neg2 b19) (neg2 b20) (neg2 b41)
  have b45 : v 45 := u4x0 h.g23.c4068 b52 b48 b49
  have b90 : v 90 := u8x0 (d12555 v h) (neg2 b75) b21 (neg2 b20) b83 (neg2 b41) b33 b42
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b13 : v 13 := u7x0 (d12481 v h) (neg2 b76) (neg2 b7) (neg2 b5) b56 b68 (neg2 b90)
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b14 : ¬ v 14 := u4x2 h.g1.c189 (neg2 b13) (neg2 b34) (neg2 b35)
  have b12 : ¬ v 12 := u4x0 h.g1.c145 (neg2 b19) (neg2 b13) (neg2 b20)
  have b82 : v 82 := u4x2 h.g33.c5995 (neg2 b54) b31 b89
  exact u4x4 h.g9.c1488 (neg2 b82) b12 b62 b14

theorem d12558 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 76 ∨ v 49 ∨ v 50 ∨ v 85 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 33 ∨ v 62 ∨ ¬ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b47 : v 47 := u4x2 h.g25.c4275 (neg2 b76) b48 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b68 : ¬ v 68 := u13x0 (d12556 v h) (neg2 b29) (neg2 b76) b49 b50 b85 (neg2 b7) b71 (neg2 b78) (neg2 b34) b62 (neg2 b35) b48
  have b5 : v 5 := u4x2 h.g5.c682 (neg2 b76) b6 b68
  have b20 : ¬ v 20 := u16x0 (d12557 v h) b68 (neg2 b29) (neg2 b76) (neg2 b43) b49 b83 (neg2 b41) (neg2 b7) (neg2 b78) (neg2 b34) b33 b62 (neg2 b35) b48 b42
  have b80 : v 80 := u4x2 h.g42.c7635 b20 (neg2 b76) b48
  have b52 : ¬ v 52 := u4x2 h.g11.c1969 (neg2 b76) b20 b68
  have b3 : v 3 := u4x0 h.g33.c5791 b71 (neg2 b80) b85
  have b45 : v 45 := u4x0 h.g23.c4068 b52 b48 b49
  exact u4x4 h.g1.c118 (neg2 b3) (neg2 b45) (neg2 b5) (neg2 b47)

theorem d12559 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u5x0 (d12551 v h) b33 b62 b48 b36
  have b50 : ¬ v 50 := u5x0 (d12547 v h) b33 b62 b48 b36
  have b57 : v 57 := u5x0 (d12544 v h) b33 b62 b48 b36
  have b85 : ¬ v 85 := u5x0 (d12536 v h) b33 b62 b48 b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b29 : ¬ v 29 := u14x0 (d12558 v h) (neg2 b76) b49 b50 b85 (neg2 b7) b71 (neg2 b78) (neg2 b34) b33 b62 (neg2 b35) b48 b42
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  have b68 : ¬ v 68 := u5x4 h.g16.c3161 (neg2 b78) b29 b33 b62
  have b90 : v 90 := u4x1 (d11625 v h) (neg2 b57) b29 b36
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b5 : v 5 := u4x2 h.g5.c682 (neg2 b76) b6 b68
  have b70 : v 70 := u5x4 h.g8.c1039 (neg2 b90) b6 b56 (neg2 b57)
  have b13 : v 13 := u7x0 (d12481 v h) (neg2 b76) (neg2 b7) (neg2 b5) b56 b68 (neg2 b90)
  have b61 : ¬ v 61 := u4x0 h.g40.c7319 b33 b83 (neg2 b89)
  have b40 : v 40 := u4x1 h.g41.c7541 (neg2 b69) b33 (neg2 b89)
  have b84 : v 84 := u4x3 h.g45.c8040 (neg2 b70) b48 (neg2 b76)
  have b14 : ¬ v 14 := u4x2 h.g1.c189 (neg2 b13) (neg2 b34) (neg2 b35)
  have b12 : ¬ v 12 := u4x0 h.g1.c208 (neg2 b40) (neg2 b13) (neg2 b41)
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b75 : v 75 := u5x2 h.g47.c8303 (neg2 b55) b42 (neg2 b84) (neg2 b91)
  exact u4x4 h.g9.c1299 (neg2 b75) b12 b61 b14

theorem d12560 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 47 ∨ v 63 ∨ v 49 ∨ v 85 ∨ v 71 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b40 : v 40 := u4x2 h.g22.c3999 (neg2 b91) b42 b63
  exact u7x7 (d12539 v h) (neg2 b56) (neg2 b47) b49 (neg2 b40) b85 b71 b48

theorem d12561 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 91 ∨ ¬ v 78 ∨ v 33 ∨ v 62 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  exact u4x4 h.g31.c5110 (neg2 b69) b36 b29 b91

theorem d12562 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b85 : ¬ v 85 := u5x0 (d12536 v h) b33 b62 b48 b36
  have b49 : ¬ v 49 := u5x0 (d12551 v h) b33 b62 b48 b36
  have b76 : ¬ v 76 := u5x0 (d12559 v h) b33 b62 b48 b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b57 : v 57 := u5x0 (d12544 v h) b33 b62 b48 b36
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b47 : v 47 := u7x0 (d12524 v h) (neg2 b90) (neg2 b57) b49 b6 b48 b42
  have b91 : ¬ v 91 := u8x0 (d12560 v h) (neg2 b47) b63 b49 b85 b71 b48 b42
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8316 b42 (neg2 b77) b49
  have b64 : v 64 := u9x4 (d12545 v h) (neg2 b77) b63 b49 (neg2 b69) (neg2 b78) (neg2 b34) b48 b36
  exact u4x4 (d11569 v h) (neg2 b64) b62 (neg2 b78) b55

theorem d12563 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 77 ∨ v 69 ∨ ¬ v 29 ∨ ¬ v 47 ∨ ¬ v 90 ∨ v 49 ∨ v 50 ∨ ¬ v 57 ∨ v 85 ∨ v 6 ∨ ¬ v 7 ∨ v 71 ∨ ¬ v 78 ∨ v 62 ∨ ¬ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b56 : ¬ v 56 := u7x0 (d12539 v h) (neg2 b47) b49 (neg2 b40) b85 b71 b48
  have b70 : v 70 := u5x4 h.g8.c1039 (neg2 b90) b6 b56 (neg2 b57)
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b19 : v 19 := u7x0 (d12486 v h) (neg2 b84) (neg2 b29) b69 (neg2 b78) b62 (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d12564 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 68 ∨ v 64 ∨ v 77 ∨ ¬ v 75 ∨ v 69 ∨ ¬ v 29 ∨ ¬ v 47 ∨ ¬ v 90 ∨ ¬ v 43 ∨ v 50 ∨ ¬ v 57 ∨ ¬ v 7 ∨ ¬ v 78 ∨ ¬ v 34 ∨ v 62 ∨ ¬ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b70 : v 70 := u5x4 h.g8.c1039 (neg2 b90) b6 b56 (neg2 b57)
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b19 : v 19 := u7x0 (d12486 v h) (neg2 b84) (neg2 b29) b69 (neg2 b78) b62 (neg2 b35)
  have b26 : ¬ v 26 := u10x0 (d12482 v h) (neg2 b19) b64 b50 (neg2 b7) (neg2 b5) (neg2 b43) b56 (neg2 b47) (neg2 b90)
  have b27 : v 27 := u4x2 h.g13.c2599 (neg2 b75) b26 b68
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  exact u4x4 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b28) (neg2 b35)

theorem d12565 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 89 ∨ ¬ v 55 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 49 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b44 : v 44 := u4x0 h.g23.c4050 (neg2 b56) b48 b49
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b38 : v 38 := u4x1 h.g33.c6028 (neg2 b55) b31 b89
  have b37 : v 37 := u4x1 h.g32.c5380 (neg2 b55) b30 b89
  exact u4x4 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38) (neg2 b45)

theorem d12566 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b34 : v 34 := u5x0 (d12501 v h) b33 b62 b48 b36
  have b78 : v 78 := u5x0 (d12521 v h) b33 b62 b48 b36
  have b71 : ¬ v 71 := u5x0 (d12530 v h) b33 b62 b48 b36
  have b7 : v 7 := u5x0 (d12531 v h) b33 b62 b48 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b85 : ¬ v 85 := u5x0 (d12536 v h) b33 b62 b48 b36
  have b57 : v 57 := u5x0 (d12544 v h) b33 b62 b48 b36
  have b50 : ¬ v 50 := u5x0 (d12547 v h) b33 b62 b48 b36
  have b49 : ¬ v 49 := u5x0 (d12551 v h) b33 b62 b48 b36
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b76 : ¬ v 76 := u5x0 (d12559 v h) b33 b62 b48 b36
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b47 : v 47 := u7x0 (d12524 v h) (neg2 b90) (neg2 b57) b49 b6 b48 b42
  have b91 : ¬ v 91 := u8x0 (d12560 v h) (neg2 b47) b63 b49 b85 b71 b48 b42
  have b29 : v 29 := u6x0 (d12561 v h) b91 (neg2 b78) b33 b62 b36
  have b69 : ¬ v 69 := u5x0 (d12562 v h) b33 b62 b48 b36
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b40 : ¬ v 40 := u17x0 (d12563 v h) b77 b69 (neg2 b29) (neg2 b47) (neg2 b90) b49 b50 (neg2 b57) b85 b6 (neg2 b7) b71 (neg2 b78) b62 (neg2 b35) b48
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b56 : ¬ v 56 := u7x0 (d12565 v h) b89 (neg2 b55) (neg2 b29) (neg2 b43) b49 b48
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  exact u18x18 (d12564 v h) b56 b68 b64 b77 (neg2 b75) b69 (neg2 b29) (neg2 b47) (neg2 b90) (neg2 b43) b50 (neg2 b57) (neg2 b7) (neg2 b78) (neg2 b34) b62 (neg2 b35) b48

theorem d12567 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 69 ∨ v 91 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b50 : ¬ v 50 := u4x3 (d11574 v h) b62 (neg2 b78) b69
  have b5 : v 5 := u4x3 (d11576 v h) b62 (neg2 b78) b69
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  exact u5x5 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b61 b42

theorem d12568 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 64 ∨ ¬ v 55 ∨ v 78 ∨ v 49 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b5 : v 5 := u4x0 h.g38.c7093 (neg2 b75) b78 b85
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b50 : ¬ v 50 := u4x3 (d11628 v h) (neg2 b57) (neg2 b71) b7
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  exact u4x4 h.g15.c3037 b29 b50 (neg2 b61) b64

theorem d12569 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 78 ∨ v 91 ∨ v 49 ∨ ¬ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b47 : v 47 := u4x1 h.g24.c4248 (neg2 b75) b48 b49
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b29 : v 29 := u8x0 (d12568 v h) b64 (neg2 b55) b78 b49 (neg2 b33) (neg2 b35) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b7 : v 7 := u5x1 (d10984 v h) b42 b36 b43 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b70 : ¬ v 70 := u5x0 h.g31.c5119 b43 b77 b36 b91
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b85 : ¬ v 85 := u4x2 (d11564 v h) (neg2 b57) b56 b70
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d12570 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 82 ∨ v 5 ∨ ¬ v 7 ∨ v 70 ∨ v 49 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 (d11663 v h) b5 (neg2 b85) b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  exact u7x7 (d10079 v h) (neg2 b63) b82 b49 b48 b42 (neg2 b7) (neg2 b6)

theorem d12571 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 70 ∨ v 78 ∨ v 69 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b85 : ¬ v 85 := u8x0 (d12570 v h) b82 b5 (neg2 b7) b70 b49 b48 b42
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b6 : v 6 := u5x0 (d10605 v h) (neg2 b71) b36 b5 b70
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b89 : v 89 := u7x0 (d10652 v h) (neg2 b71) b34 b49 b42 b36 b5
  exact u4x4 h.g8.c1027 (neg2 b89) b5 b63 b70

theorem d12572 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 7 ∨ v 49 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b75 : ¬ v 75 := u4x0 h.g24.c4248 b47 b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b50 : ¬ v 50 := u5x0 h.g46.c8172 b7 b75 b42 b49
  have b57 : ¬ v 57 := u5x0 h.g48.c8361 b7 b76 b42 b49
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d12573 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 90 ∨ ¬ v 5 ∨ v 70 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x1 h.g8.c1042 (neg2 b90) b56 b70
  have b34 : v 34 := u4x1 h.g18.c3472 (neg2 b90) b56 b70
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d12574 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 78 ∨ v 69 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : ¬ v 7 := u8x0 (d12571 v h) b70 b78 b69 b49 b62 b48 b36
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b43 : v 43 := u5x3 (d10984 v h) b42 b7 b36 b49
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b47 : v 47 := u5x0 (d12572 v h) b7 b49 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b5 : v 5 := u7x5 (d10496 v h) b78 b42 b49 b36 b29 b70
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b56 : v 56 := u5x0 (d12573 v h) (neg2 b90) (neg2 b5) b70 (neg2 b33)
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d12575 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 91 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b78 : ¬ v 78 := u7x0 (d12567 v h) b69 b91 b49 b62 b48 b36
  have b55 : ¬ v 55 := u7x0 (d12569 v h) b78 b91 b49 (neg2 b33) b48 b36
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b70 : v 70 := u7x0 (d12574 v h) b78 b69 b49 b62 b48 b36
  have b34 : v 34 := u4x2 h.g45.c8049 (neg2 b70) b48 b84
  have b76 : ¬ v 76 := u4x2 h.g45.c8040 (neg2 b70) b48 b84
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b7 : v 7 := u4x0 h.g46.c8073 (neg2 b77) b42 b49
  have b85 : ¬ v 85 := u5x4 (d9286 v h) b49 b42 (neg2 b77) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  exact u9x9 (d12330 v h) b91 b75 (neg2 b33) b76 (neg2 b71) b6 b5 b48 b36

theorem d12576 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b69 : v 69 := u6x0 (d12575 v h) b91 b49 b62 b48 b36
  have b85 : ¬ v 85 := u4x0 (d12499 v h) b49 (neg2 b69) b36
  have b71 : ¬ v 71 := u4x2 h.g31.c5101 (neg2 b69) b36 b91
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b29 : v 29 := u4x2 h.g31.c5110 (neg2 b69) b36 b91
  have b7 : v 7 := u4x0 h.g45.c8064 b71 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8316 b42 (neg2 b77) b49
  have b47 : v 47 := u4x2 h.g25.c4302 (neg2 b77) b49 b48
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b78 : ¬ v 78 := u5x0 h.g25.c4311 b43 b55 b48 b49
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d12577 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 91 ∨ v 49 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b56 : ¬ v 56 := u4x2 h.g25.c4293 (neg2 b77) b49 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  exact u4x4 h.g22.c3981 (neg2 b91) b42 b56 b63

theorem d12578 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 7 ∨ v 78 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : v 91 := u5x0 (d12576 v h) b49 b62 b48 b36
  have b77 : ¬ v 77 := u5x0 (d12577 v h) (neg2 b91) b49 b48 b42
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b47 : v 47 := u5x2 h.g25.c4272 (neg2 b76) b48 (neg2 b63) b49
  have b6 : v 6 := u4x0 h.g42.c7581 (neg2 b76) b78 b48
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b82 : v 82 := u7x1 (d10079 v h) (neg2 b63) b49 b48 b42 (neg2 b7) (neg2 b6)
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b29 : v 29 := u4x0 h.g15.c3049 (neg2 b54) b34 b64
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12579 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 78 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : v 91 := u5x0 (d12576 v h) b49 b62 b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b63 : ¬ v 63 := u7x0 (d12578 v h) (neg2 b7) b78 b49 b62 b48 b36
  have b56 : v 56 := u4x2 h.g22.c3981 (neg2 b91) b42 b63
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b47 : v 47 := u5x1 h.g24.c4239 (neg2 b75) (neg2 b56) b48 b49
  have b85 : v 85 := u4x3 h.g38.c7093 b5 (neg2 b75) b78
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u3x3 (d10810 v h) b29 (neg2 b85) b36

theorem d12580 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 85 ∨ ¬ v 47 ∨ v 78 ∨ v 49 ∨ ¬ v 33 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b5 : v 5 := u4x0 h.g38.c7093 (neg2 b75) b78 b85
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d12581 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : v 91 := u5x0 (d12576 v h) b49 b62 b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : ¬ v 7 := u6x0 (d12579 v h) b78 b49 b62 b48 b36
  have b71 : v 71 := u4x1 h.g45.c8058 b7 b78 b49
  have b47 : v 47 := u5x0 (d12572 v h) b7 b49 b48 b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b56 : ¬ v 56 := u8x0 (d12580 v h) b85 (neg2 b47) b78 b49 (neg2 b33) b48 b42
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b6 : v 6 := u4x3 h.g8.c1071 (neg2 b91) b7 b56
  have b41 : v 41 := u4x3 h.g22.c3987 (neg2 b91) b42 b56
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b75 : v 75 := u5x2 h.g46.c8172 (neg2 b50) b7 b42 b49
  exact u4x4 h.g38.c7093 b5 (neg2 b75) b78 b85

theorem d12582 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 56 ∨ ¬ v 78 ∨ ¬ v 91 ∨ v 62 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d12583 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : v 78 := u5x0 (d12581 v h) b49 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : v 91 := u5x0 (d12576 v h) b49 b62 b48 b36
  have b77 : ¬ v 77 := u5x0 (d12577 v h) (neg2 b91) b49 b48 b42
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b47 : v 47 := u5x2 h.g25.c4272 (neg2 b76) b48 (neg2 b63) b49
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b7 : v 7 := u6x0 (d12582 v h) b56 (neg2 b78) (neg2 b91) b62 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  have b69 : v 69 := u4x2 (d11576 v h) b62 (neg2 b78) b5
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b68 : ¬ v 68 := u5x4 h.g16.c3152 (neg2 b78) b29 (neg2 b54) b62
  have b34 : v 34 := u4x2 h.g15.c3049 b29 (neg2 b54) b64
  have b6 : v 6 := u4x1 h.g5.c682 (neg2 b76) b5 b68
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d12584 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : v 91 := u5x0 (d12576 v h) b49 b62 b48 b36
  have b77 : ¬ v 77 := u5x0 (d12577 v h) (neg2 b91) b49 b48 b42
  have b56 : v 56 := u5x0 (d12583 v h) b49 b62 b48 b36
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b84 : ¬ v 84 := u4x0 h.g26.c4476 b49 (neg2 b56) b62
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b76 : ¬ v 76 := u4x0 h.g25.c4266 b48 (neg2 b56) b49
  have b44 : v 44 := u4x0 h.g23.c4050 (neg2 b56) b48 b49
  have b47 : v 47 := u5x1 h.g24.c4239 (neg2 b75) (neg2 b56) b48 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b30 : ¬ v 30 := u4x0 h.g3.c408 (neg2 b44) (neg2 b33) (neg2 b47)
  have b40 : v 40 := u5x2 h.g22.c3997 (neg2 b91) b42 b63 b70
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b38 : ¬ v 38 := u4x0 h.g4.c433 (neg2 b45) (neg2 b40) (neg2 b47)
  have b37 : ¬ v 37 := u4x0 h.g4.c429 (neg2 b44) (neg2 b40) (neg2 b47)
  have b3 : v 3 := u4x0 h.g33.c5812 b31 b38 b85
  have b2 : v 2 := u4x0 h.g31.c5164 b30 b37 b85
  exact u4x4 h.g1.c112 (neg2 b2) (neg2 b44) (neg2 b3) (neg2 b45)

theorem d12585 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 76 ∨ v 63 ∨ ¬ v 91 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 h.g48.c8360 b7 b76 b42 (neg2 b91)
  have b50 : ¬ v 50 := u4x2 h.g8.c1074 (neg2 b91) b7 b63
  exact u4x4 h.g19.c3522 b36 b50 b57 b42

theorem d12586 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 56 ∨ v 47 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d12587 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 89 ∨ v 5 ∨ ¬ v 40 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b43 : v 43 := u4x1 h.g28.c4743 (neg2 b56) b75 b36
  have b41 : v 41 := u4x3 h.g44.c7848 (neg2 b56) b48 b75
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d12588 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 40 ∨ v 55 ∨ v 63 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d12586 v h) (neg2 b56) b47 b48
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  have b75 : v 75 := u8x0 (d12587 v h) b89 b5 (neg2 b40) (neg2 b56) b62 b48 b36
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b78 : v 78 := u4x2 h.g38.c7095 b5 (neg2 b75) b47
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b29 : v 29 := u5x1 h.g16.c3143 (neg2 b78) b55 b62 (neg2 b68)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12589 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 91 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x2 h.g22.c3990 (neg2 b91) b42 b63
  have b40 : v 40 := u4x2 h.g22.c3999 (neg2 b91) b42 b63
  have b5 : v 5 := u8x0 (d12588 v h) (neg2 b40) b55 b63 (neg2 b56) b62 b48 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b50 : ¬ v 50 := u4x2 h.g8.c1074 (neg2 b91) b7 b63
  have b84 : ¬ v 84 := u4x0 h.g7.c876 b7 b55 b62
  have b76 : v 76 := u5x1 (d12585 v h) b7 b63 (neg2 b91) b36
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b34 : v 34 := u5x4 (d12161 v h) b48 (neg2 b76) b47 b84
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d12590 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 78 ∨ ¬ v 40 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  exact u4x4 h.g42.c7590 b6 b34 b78 b48

theorem d12591 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 29 ∨ v 85 ∨ ¬ v 5 ∨ v 70 ∨ ¬ v 56 ∨ ¬ v 33 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b34 : v 34 := u4x2 h.g44.c7866 (neg2 b56) b48 b41
  have b6 : v 6 := u7x5 (d11057 v h) b41 b29 b85 b42 b36 b70
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d12592 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 90 ∨ ¬ v 71 ∨ v 7 ∨ ¬ v 5 ∨ v 70 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  exact u4x4 (d11660 v h) b54 (neg2 b71) b7 b6

theorem d12593 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : v 63 := u6x0 (d12589 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d12586 v h) (neg2 b56) b47 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8063 b7 b42 (neg2 b91)
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b41 : v 41 := u9x0 (d12591 v h) b29 b85 (neg2 b5) b70 (neg2 b56) (neg2 b33) b48 b36
  have b40 : ¬ v 40 := u8x0 (d12592 v h) (neg2 b41) (neg2 b90) (neg2 b71) b7 (neg2 b5) b70 (neg2 b33)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b61 : v 61 := u5x3 h.g20.c3648 (neg2 b71) b36 b40 b42
  have b76 : v 76 := u4x2 h.g40.c7362 (neg2 b63) b47 b40
  have b50 : ¬ v 50 := u4x3 (d11628 v h) (neg2 b57) (neg2 b71) b7
  have b68 : ¬ v 68 := u4x3 h.g15.c3038 b29 b50 (neg2 b61)
  exact u4x4 h.g25.c4264 (neg2 b76) b48 (neg2 b56) b68

theorem d12594 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 5 ∨ ¬ v 63 ∨ v 70 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b6 : v 6 := u7x5 (d11911 v h) b47 (neg2 b57) b40 b5 b48 b36
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b89 : ¬ v 89 := u4x0 h.g8.c1030 b5 (neg2 b57) b70
  have b7 : v 7 := u4x3 (d11646 v h) (neg2 b57) (neg2 b71) b5
  have b64 : ¬ v 64 := u4x0 (d11653 v h) (neg2 b57) b5 (neg2 b71)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d12595 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 43 ∨ ¬ v 91 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d12586 v h) (neg2 b56) b47 b48
  have b63 : v 63 := u6x0 (d12589 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b5 : ¬ v 5 := u6x0 (d12593 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b40 : v 40 := u7x0 (d12594 v h) b5 (neg2 b63) b70 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b75 : ¬ v 75 := u4x1 h.g38.c7098 b5 (neg2 b82) b47
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b76 : v 76 := u4x2 h.g40.c7359 (neg2 b63) b47 (neg2 b82)
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b89 : v 89 := u8x1 (d12587 v h) b75 b5 (neg2 b40) (neg2 b56) b62 b48 b36
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b21 : v 21 := u4x1 h.g11.c2172 (neg2 b84) b55 b62
  have b19 : ¬ v 19 := u4x0 h.g2.c272 (neg2 b33) (neg2 b21) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1756 b15 b19 b57 b64

theorem d12596 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 91 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 (d12586 v h) (neg2 b56) b47 b48
  have b63 : v 63 := u6x0 (d12589 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b5 : ¬ v 5 := u6x0 (d12593 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b40 : v 40 := u7x0 (d12594 v h) b5 (neg2 b63) b70 b62 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b43 : v 43 := u4x1 h.g30.c4950 (neg2 b63) b29 b36
  have b34 : v 34 := u7x0 (d12595 v h) (neg2 b43) (neg2 b91) (neg2 b56) b62 b48 b36
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b78 : v 78 := u4x2 h.g38.c7093 b5 (neg2 b75) b85
  have b68 : v 68 := u5x4 h.g24.c4234 (neg2 b75) b47 (neg2 b56) (neg2 b63)
  exact u5x5 h.g16.c3143 (neg2 b78) b29 b55 b62 (neg2 b68)

theorem d12597 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u6x0 (d12593 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b29 : v 29 := u6x0 (d12596 v h) (neg2 b91) (neg2 b56) b62 b48 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  exact u4x4 (d11737 v h) (neg2 b64) b62 b5 (neg2 b78)

theorem d12598 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  exact u4x4 (d11737 v h) (neg2 b64) b62 b5 (neg2 b78)

theorem d12599 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u5x0 (d12597 v h) (neg2 b56) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b43 : v 43 := u6x0 (d12598 v h) b5 (neg2 b56) b62 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d12600 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 91 ∨ ¬ v 56 ∨ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d12601 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ v 71 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d12602 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : ¬ v 70 := u4x0 (d12586 v h) (neg2 b56) b47 b48
  have b91 : ¬ v 91 := u5x0 (d12597 v h) (neg2 b56) b62 b48 b36
  have b5 : v 5 := u5x0 (d12599 v h) (neg2 b56) b62 b48 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b29 : v 29 := u6x0 (d12600 v h) b91 (neg2 b56) b47 b48 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b40 : v 40 := u6x0 (d11094 v h) (neg2 b75) (neg2 b85) b36 b47 b70
  have b34 : ¬ v 34 := u6x0 (d12601 v h) (neg2 b40) b71 (neg2 b5) (neg2 b33) b48
  have b55 : ¬ v 55 := u6x2 (d12247 v h) b48 (neg2 b85) b47 b34 b36
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  exact u4x4 h.g7.c876 (neg2 b84) b7 b55 b62

theorem d12603 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 7 ∨ ¬ v 5 ∨ v 70 ∨ ¬ v 75 ∨ v 56 ∨ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : v 6 := u4x3 (d11558 v h) (neg2 b85) b56 b7
  have b41 : v 41 := u5x3 h.g21.c3825 (neg2 b85) b36 b56 b42
  have b40 : v 40 := u6x0 (d11094 v h) (neg2 b75) (neg2 b85) b36 b47 b70
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12604 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 70 ∨ ¬ v 75 ∨ v 56 ∨ ¬ v 49 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b90 : ¬ v 90 := u5x1 (d12573 v h) b56 (neg2 b5) b70 (neg2 b33)
  have b85 : ¬ v 85 := u8x0 (d12603 v h) b7 (neg2 b5) b70 (neg2 b75) b56 b47 b36
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b29 : v 29 := u6x3 (d10856 v h) b90 (neg2 b71) b7 b36 b42
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12605 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b56 : ¬ v 56 := u4x0 (d12602 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b5 : ¬ v 5 := u8x0 (d12604 v h) b70 (neg2 b75) b56 (neg2 b49) (neg2 b33) (neg2 b35) b36
  have b78 : v 78 := u4x2 h.g38.c7095 b5 (neg2 b75) b47
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b55 : v 55 := u5x2 h.g16.c3143 (neg2 b78) b29 b62 (neg2 b68)
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  exact u4x4 h.g8.c1030 (neg2 b89) b5 (neg2 b57) b70

theorem d12606 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 29 ∨ v 70 ∨ v 5 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : ¬ v 75 := u4x0 (d12605 v h) b62 b48 b36
  have b56 : ¬ v 56 := u4x0 (d12602 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : v 91 := u4x3 h.g31.c5083 (neg2 b68) b29 b36
  have b41 : v 41 := u4x3 h.g22.c3987 (neg2 b91) b42 b56
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b55 : ¬ v 55 := u4x0 h.g47.c8306 b42 b75 (neg2 b91)
  have b40 : v 40 := u7x0 (d12594 v h) b5 (neg2 b63) b70 b62 b48 b36
  have b78 : ¬ v 78 := u5x0 h.g16.c3143 b29 b55 b62 (neg2 b68)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3473 b34 b56 (neg2 b68)
  exact u6x6 (d10495 v h) b90 (neg2 b71) b42 b36 b29 b5

theorem d12607 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 68 ∨ v 29 ∨ v 70 ∨ v 5 ∨ v 56 ∨ v 47 ∨ ¬ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b57 : ¬ v 57 := u5x0 (d10391 v h) b68 b78 b5 b70
  have b90 : v 90 := u6x0 (d10495 v h) (neg2 b71) b42 b36 b29 b5
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b41 : v 41 := u4x1 h.g22.c3960 (neg2 b90) b56 b42
  have b34 : v 34 := u4x1 h.g18.c3472 (neg2 b90) b56 b70
  exact u4x4 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34) (neg2 b41)

theorem d12608 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 21 ∨ v 14 ∨ ¬ v 20 ∨ ¬ v 13 ∨ ¬ v 78 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : ¬ v 14 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u5x1 h.g9.c1362 (neg2 b78) b55 b62 b14
  have b15 : v 15 := u5x1 h.g11.c2010 (neg2 b78) b55 b62 b21
  exact u4x4 h.g1.c131 (neg2 b8) (neg2 b15) (neg2 b13) (neg2 b20)

theorem d12609 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 70 ∨ v 5 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x0 (d12605 v h) b62 b48 b36
  have b56 : ¬ v 56 := u4x0 (d12602 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b68 : ¬ v 68 := u7x0 (d12606 v h) b29 b70 b5 b62 b48 b36
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b78 : v 78 := u9x0 (d12607 v h) b68 b29 b70 b5 b56 b47 (neg2 b33) b36
  have b69 : v 69 := u4x2 (d11576 v h) b62 (neg2 b78) b5
  have b7 : v 7 := u4x2 (d11584 v h) (neg2 b78) b62 b5
  have b6 : v 6 := u6x0 (d10506 v h) (neg2 b78) b36 b29 b5 b70
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b63 : v 63 := u4x3 h.g22.c3981 (neg2 b91) b42 b56
  have b83 : v 83 := u4x3 h.g40.c7356 (neg2 b63) b47 b76
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b20 : v 20 := u4x0 h.g42.c7647 b34 (neg2 b83) b48
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b6) (neg2 b13) (neg2 b7)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b55 : v 55 := u7x0 (d12608 v h) b21 b14 (neg2 b20) (neg2 b13) (neg2 b78) b62
  exact u4x4 h.g47.c8306 (neg2 b55) b42 b75 (neg2 b91)

theorem d12610 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 5 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  exact u4x4 (d11737 v h) (neg2 b64) b62 b5 (neg2 b78)

theorem d12611 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b56 : ¬ v 56 := u4x0 (d12602 v h) b62 b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u5x0 (d12610 v h) b5 b62 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b70 : v 70 := u6x1 (d12609 v h) b29 b5 b62 b48 b36
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b57 : ¬ v 57 := u5x0 h.g39.c7194 b5 b76 b83 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b7 : v 7 := u5x4 h.g8.c1020 (neg2 b89) b5 (neg2 b50) b63
  have b78 : ¬ v 78 := u4x1 (d11576 v h) b62 b69 b5
  exact u6x6 (d12518 v h) (neg2 b46) (neg2 b7) b85 (neg2 b49) b78 (neg2 b35)

theorem d12612 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 7 ∨ ¬ v 5 ∨ v 56 ∨ v 47 ∨ ¬ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b6 : v 6 := u4x1 h.g8.c1044 (neg2 b90) b56 b7
  have b70 : v 70 := u5x3 (d12573 v h) b56 (neg2 b90) (neg2 b5) (neg2 b33)
  have b41 : v 41 := u4x1 h.g22.c3960 (neg2 b90) b56 b42
  have b40 : v 40 := u4x3 h.g41.c7551 (neg2 b70) b47 b77
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12613 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b33 : v 33 := u4x0 (d12566 v h) b62 b48 b36
  have b49 : v 49 := u4x0 (d12584 v h) b62 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b56 : ¬ v 56 := u4x0 (d12602 v h) b62 b48 b36
  have b75 : ¬ v 75 := u4x0 (d12605 v h) b62 b48 b36
  have b5 : v 5 := u4x0 (d12611 v h) b62 b48 b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b29 : v 29 := u7x0 (d12612 v h) b7 (neg2 b5) b56 b47 (neg2 b33) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b50 : ¬ v 50 := u4x0 (d11722 v h) b75 b43 b36
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  exact u4x4 (d11563 v h) (neg2 b57) (neg2 b85) b56 b7

theorem d12614 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 5 ∨ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b77 : v 77 := u5x1 (d12039 v h) b43 b47 b48 b36
  have b6 : v 6 := u4x1 h.g5.c674 (neg2 b76) (neg2 b50) (neg2 b64)
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  exact u5x5 (d12514 v h) b41 (neg2 b76) (neg2 b90) b48 b42

theorem d12615 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 47 ∨ ¬ v 62 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  exact u4x4 h.g25.c4275 (neg2 b76) b48 b47 b49

theorem d12616 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b49 : v 49 := u5x0 (d12615 v h) b47 (neg2 b62) b48 b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b43 : v 43 := u5x0 (d12614 v h) (neg2 b5) b47 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b6 : v 6 := u5x3 (d12370 v h) (neg2 b50) (neg2 b90) b47 b48
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b76 : ¬ v 76 := u5x1 (d12514 v h) b41 (neg2 b90) b48 b42
  have b91 : v 91 := u6x1 (d12600 v h) b29 (neg2 b56) b47 b48 b36
  exact u4x4 h.g48.c8495 (neg2 b62) b42 b76 (neg2 b91)

theorem d12617 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 29 ∨ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b5 : ¬ v 5 := u4x0 (d12616 v h) b47 b48 b36
  have b49 : v 49 := u5x0 (d12615 v h) b47 (neg2 b62) b48 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b91 : ¬ v 91 := u4x3 h.g48.c8495 (neg2 b62) b42 b76
  have b56 : ¬ v 56 := u6x2 (d12600 v h) b29 b91 b47 b48 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b64 : ¬ v 64 := u4x0 (d11709 v h) b91 b36 b29
  have b41 : v 41 := u4x1 h.g22.c3960 (neg2 b90) b56 b42
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b57 : ¬ v 57 := u5x0 h.g39.c7194 b5 b76 b83 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b33 : v 33 := u4x1 h.g15.c3052 b29 b57 b64
  have b70 : v 70 := u4x3 h.g8.c1027 (neg2 b89) b5 b63
  have b7 : v 7 := u4x3 h.g8.c1029 (neg2 b89) b5 b63
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b78 : v 78 := u6x4 (d12518 v h) (neg2 b46) (neg2 b7) b85 (neg2 b49) (neg2 b35)
  exact u5x5 h.g16.c3148 (neg2 b78) b29 b55 b34 b69

theorem d12618 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u4x0 (d12616 v h) b47 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b76 : v 76 := u5x0 (d12617 v h) b29 b47 b48 b36
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b91 : v 91 := u4x3 h.g31.c5083 (neg2 b68) b29 b36
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b56 : v 56 := u4x2 h.g22.c3984 (neg2 b91) b42 (neg2 b62)
  have b54 : ¬ v 54 := u4x1 h.g15.c3044 b29 b57 (neg2 b68)
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b71 : ¬ v 71 := u5x0 h.g20.c3633 b36 b54 (neg2 b62) b42
  exact u4x4 h.g38.c7089 b5 b71 (neg2 b82) b47

theorem d12619 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b49 : v 49 := u5x0 (d12615 v h) b47 (neg2 b62) b48 b42
  have b5 : ¬ v 5 := u4x0 (d12616 v h) b47 b48 b36
  have b29 : v 29 := u4x0 (d12618 v h) b47 b48 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b76 : v 76 := u4x2 h.g29.c4905 (neg2 b62) b36 b43
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b77 : v 77 := u5x1 (d12039 v h) b43 b47 b48 b36
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b6 : v 6 := u4x1 h.g5.c683 (neg2 b76) b5 (neg2 b64)
  have b61 : v 61 := u4x2 h.g5.c650 (neg2 b75) b5 (neg2 b64)
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b34 : v 34 := u5x1 h.g18.c3469 (neg2 b90) b56 (neg2 b61) b70
  have b85 : ¬ v 85 := u5x0 h.g21.c3822 b36 b56 (neg2 b62) b42
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  exact u4x4 h.g45.c8062 b7 b71 b42 b85

theorem d12620 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 70 ∨ v 56 ∨ v 5 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  have b85 : ¬ v 85 := u5x0 h.g21.c3822 b36 b56 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  have b6 : v 6 := u5x1 h.g43.c7689 (neg2 b50) (neg2 b76) b82 b48
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b77 : ¬ v 77 := u4x2 h.g48.c8503 (neg2 b62) b42 b90
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  exact u5x5 h.g25.c4309 (neg2 b78) b43 b55 b48 b69

theorem d12621 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 56 ∨ v 5 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b71 : v 71 := u8x0 (d12620 v h) b70 b56 b5 (neg2 b76) (neg2 b29) b48 b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b6 : v 6 := u5x0 (d10605 v h) (neg2 b71) b36 b5 b70
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b63 : v 63 := u5x3 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b70
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b7 : v 7 := u6x4 (d11794 v h) (neg2 b71) b83 (neg2 b50) b33 b36
  have b82 : ¬ v 82 := u4x2 h.g38.c7106 b5 b33 (neg2 b89)
  exact u7x7 (d10079 v h) (neg2 b63) b82 b49 b48 b42 (neg2 b7) (neg2 b6)

theorem d12622 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 5 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b85 : ¬ v 85 := u5x0 h.g21.c3822 b36 b56 (neg2 b62) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  have b70 : v 70 := u7x0 (d12621 v h) b56 b5 (neg2 b76) (neg2 b29) b48 b36
  have b84 : v 84 := u5x3 h.g45.c8038 (neg2 b70) b48 (neg2 b76) b91
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  exact u5x5 h.g25.c4310 (neg2 b78) b43 b55 b48 (neg2 b70)

theorem d12623 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b56 : v 56 := u6x0 (d12622 v h) b5 (neg2 b76) (neg2 b29) b48 b36
  have b49 : v 49 := u4x3 h.g25.c4266 (neg2 b76) b48 (neg2 b56)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b61 : ¬ v 61 := u4x2 h.g17.c3272 (neg2 b82) b33 (neg2 b68)
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  exact u4x4 h.g5.c650 (neg2 b75) b5 b61 (neg2 b64)

theorem d12624 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 5 ∨ ¬ v 76 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x3 h.g25.c4266 (neg2 b76) b48 (neg2 b56)
  have b41 : v 41 := u4x3 h.g44.c7857 (neg2 b56) b48 (neg2 b76)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b91 : v 91 := u4x3 h.g41.c7510 (neg2 b68) b33 (neg2 b82)
  exact u4x4 h.g8.c1080 (neg2 b91) b7 (neg2 b50) b6

theorem d12625 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 76 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b5 : v 5 := u5x0 (d12623 v h) (neg2 b76) (neg2 b29) b48 b36
  have b56 : ¬ v 56 := u8x0 (d12624 v h) (neg2 b5) (neg2 b76) (neg2 b47) (neg2 b50) (neg2 b40) (neg2 b35) b48
  have b85 : ¬ v 85 := u5x0 h.g21.c3822 b36 b56 (neg2 b62) b42
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  exact u4x4 (d10664 v h) (neg2 b71) b43 b42 b36

theorem d12626 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 49 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b43 : v 43 := u5x3 (d10984 v h) b42 b7 b36 b49
  have b33 : v 33 := u6x3 (d11794 v h) (neg2 b71) b83 (neg2 b50) b7 b36
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12627 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b5 : v 5 := u5x0 (d12623 v h) (neg2 b76) (neg2 b29) b48 b36
  have b56 : ¬ v 56 := u8x0 (d12624 v h) (neg2 b5) (neg2 b76) (neg2 b47) (neg2 b50) (neg2 b40) (neg2 b35) b48
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  have b49 : ¬ v 49 := u5x0 (d12625 v h) (neg2 b76) (neg2 b29) b48 b36
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b7 : v 7 := u5x0 (d12626 v h) b49 (neg2 b29) b48 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b68 : ¬ v 68 := u5x0 h.g41.c7489 b33 b77 b84 b91
  have b6 : v 6 := u4x1 h.g5.c673 (neg2 b76) (neg2 b50) b68
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b90 : ¬ v 90 := u4x0 h.g22.c3960 b41 b56 b42
  exact u7x7 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b62) (neg2 b6)

theorem d12628 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b76 : ¬ v 76 := u4x0 (d12627 v h) (neg2 b29) b48 b36
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b43 : v 43 := u4x3 h.g29.c4905 (neg2 b62) b36 b76
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12629 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b29 : ¬ v 29 := u3x0 (d12628 v h) b48 b36
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b49 : v 49 := u4x3 h.g48.c8496 (neg2 b62) b42 b76
  have b91 : ¬ v 91 := u4x3 h.g48.c8495 (neg2 b62) b42 b76
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b64 : ¬ v 64 := u4x0 (d11709 v h) b91 b36 b29
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b71 : ¬ v 71 := u4x0 (d11616 v h) b68 b61 (neg2 b50)
  have b5 : v 5 := u5x1 h.g39.c7211 (neg2 b57) b33 b83 (neg2 b89)
  have b7 : v 7 := u4x0 h.g45.c8062 b71 b42 b85
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d12630 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 49 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b76 : v 76 := u3x0 (d12629 v h) b48 b36
  have b29 : ¬ v 29 := u3x0 (d12628 v h) b48 b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b6 : v 6 := u5x1 h.g43.c7689 (neg2 b50) (neg2 b76) b82 b48
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  exact u5x5 h.g16.c3166 (neg2 b78) b29 b33 b34 b69

theorem d12631 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b29 : ¬ v 29 := u3x0 (d12628 v h) b48 b36
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b47 : v 47 := u3x0 (d12619 v h) b48 b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x0 (d12630 v h) (neg2 b49) b48 b36
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b83 : v 83 := u6x1 (d11794 v h) (neg2 b71) (neg2 b50) b33 b7 b36
  have b61 : v 61 := u4x1 (d11615 v h) (neg2 b71) (neg2 b50) b7
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  exact u4x4 h.g18.c3460 (neg2 b89) b33 (neg2 b61) b70

theorem d12632 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b35 : v 35 := u3x0 (d12462 v h) b48 b36
  have b62 : v 62 := u3x0 (d12613 v h) b48 b36
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b29 : ¬ v 29 := u3x0 (d12628 v h) b48 b36
  have b90 : v 90 := u4x3 h.g30.c4921 (neg2 b62) b36 b29
  have b76 : v 76 := u3x0 (d12629 v h) b48 b36
  have b41 : v 41 := u5x0 (d12514 v h) (neg2 b76) (neg2 b90) b48 b42
  have b49 : ¬ v 49 := u3x0 (d12631 v h) b48 b36
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  have b6 : v 6 := u4x1 h.g8.c1051 (neg2 b90) (neg2 b50) b70
  have b34 : v 34 := u4x1 h.g18.c3472 (neg2 b90) b56 b70
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b64 : ¬ v 64 := u4x0 (d11709 v h) b91 b36 b29
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b57 : ¬ v 57 := u5x0 (d10379 v h) b68 b7 b49 b5
  exact u4x4 h.g15.c3052 b29 b33 b57 b64

theorem d12633 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 33 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u5x3 (d10984 v h) b42 b7 b36 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : v 75 := u5x2 h.g46.c8172 (neg2 b50) b7 b42 b49
  have b83 : v 83 := u6x1 (d11794 v h) (neg2 b71) (neg2 b50) b33 b7 b36
  have b57 : ¬ v 57 := u4x0 (d11628 v h) (neg2 b71) b7 (neg2 b50)
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b69 : v 69 := u4x3 h.g17.c3301 (neg2 b83) b34 b33
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b63 : v 63 := u4x3 h.g8.c1074 (neg2 b91) b7 (neg2 b50)
  have b47 : v 47 := u4x1 h.g24.c4245 (neg2 b75) (neg2 b63) b49
  have b84 : ¬ v 84 := u5x0 h.g26.c4469 b49 b55 (neg2 b63) (neg2 b70)
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  exact u9x9 (d11494 v h) b77 b84 b33 b42 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)

theorem d12634 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 (d12633 v h) b33 b7 b49 b36
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b76 : v 76 := u5x2 h.g48.c8361 (neg2 b57) b7 b42 b49
  have b5 : v 5 := u4x2 (d11646 v h) (neg2 b57) (neg2 b71) b7
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b78 : v 78 := u4x2 h.g42.c7579 b6 (neg2 b76) b85
  have b56 : v 56 := u5x2 h.g8.c1041 (neg2 b90) b6 (neg2 b57) b7
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b55 : v 55 := u4x2 (d11581 v h) (neg2 b78) (neg2 b57) b7
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  exact u5x5 h.g40.c7310 (neg2 b61) b33 (neg2 b75) b83 (neg2 b89)

theorem d12635 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 89 ∨ ¬ v 5 ∨ ¬ v 90 ∨ v 50 ∨ ¬ v 33 ∨ ¬ v 43 ∨ v 77 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u5x1 h.g41.c7544 (neg2 b70) b77 b84 (neg2 b89)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  exact u5x5 h.g44.c7886 (neg2 b64) b6 b34 b84 (neg2 b90)

theorem d12636 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 5 ∨ ¬ v 90 ∨ v 62 ∨ v 7 ∨ v 49 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : v 47 := u4x2 h.g26.c4485 (neg2 b84) b49 b62
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  exact u4x4 h.g8.c1044 (neg2 b90) b6 b56 b7

theorem d12637 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b33 : v 33 := u4x0 (d12634 v h) b7 b49 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u5x3 (d10984 v h) b42 b7 b36 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b5 : v 5 := u4x2 (d11646 v h) (neg2 b57) (neg2 b71) b7
  have b84 : ¬ v 84 := u7x0 (d12636 v h) (neg2 b5) (neg2 b90) b62 b7 b49 (neg2 b48)
  have b47 : v 47 := u4x1 h.g41.c7545 (neg2 b70) b77 b84
  have b89 : ¬ v 89 := u9x1 (d12635 v h) b84 (neg2 b5) (neg2 b90) b50 (neg2 b33) (neg2 b43) b77 (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u6x6 (d10777 v h) b89 b7 b6 b29 b36 b85

theorem d12638 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b50 : v 50 := u4x0 (d12637 v h) b7 b49 b36
  have b57 : ¬ v 57 := u4x0 (d11628 v h) (neg2 b71) b7 (neg2 b50)
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b6 : v 6 := u4x2 (d11701 v h) (neg2 b50) (neg2 b71) b7
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b75 : v 75 := u5x2 h.g46.c8172 (neg2 b50) b7 b42 b49
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b54 : v 54 := u5x2 h.g20.c3636 (neg2 b71) b36 b41 b42
  have b84 : v 84 := u5x3 h.g42.c7553 (neg2 b70) b47 (neg2 b75) (neg2 b89)
  have b90 : ¬ v 90 := u4x3 h.g43.c7811 (neg2 b54) b34 b41
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  exact u4x4 h.g29.c4912 (neg2 b62) b36 (neg2 b71) b90

theorem d12639 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g45.c8064 b7 b42 b49
  have b77 : ¬ v 77 := u4x1 h.g46.c8073 b7 b42 b49
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b33 : v 33 := u4x0 (d12634 v h) b7 b49 b36
  have b50 : v 50 := u4x0 (d12637 v h) b7 b49 b36
  have b75 : v 75 := u5x2 h.g46.c8172 (neg2 b50) b7 b42 b49
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b57 : ¬ v 57 := u4x0 (d11628 v h) (neg2 b71) b7 (neg2 b50)
  have b6 : v 6 := u4x2 (d11701 v h) (neg2 b50) (neg2 b71) b7
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b5 : ¬ v 5 := u4x0 (d12638 v h) b7 b49 b36
  have b63 : v 63 := u5x3 h.g8.c1020 (neg2 b89) b5 (neg2 b50) b7
  have b47 : v 47 := u4x1 h.g24.c4245 (neg2 b75) (neg2 b63) b49
  have b84 : ¬ v 84 := u5x0 h.g26.c4469 b49 b55 (neg2 b63) (neg2 b70)
  have b45 : ¬ v 45 := u7x0 (d11497 v h) (neg2 b6) b85 (neg2 b33) (neg2 b47) (neg2 b40) (neg2 b48)
  exact u4x4 h.g34.c6411 (neg2 b70) b45 b77 b84

theorem d12640 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 43 ∨ ¬ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u6x2 (d11498 v h) b42 (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d12641 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 84 ∨ ¬ v 89 ∨ v 34 ∨ v 5 ∨ ¬ v 71 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b76 : v 76 := u5x2 h.g39.c7199 (neg2 b57) b5 b40 (neg2 b89)
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b68 : v 68 := u4x2 (d11634 v h) (neg2 b57) (neg2 b71) b5
  exact u5x5 h.g45.c7985 (neg2 b68) b34 (neg2 b76) b84 (neg2 b90)

theorem d12642 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 6 ∨ v 5 ∨ ¬ v 71 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b89 : v 89 := u7x0 (d10652 v h) (neg2 b71) b34 b49 b42 b36 b5
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : v 40 := u7x0 (d12641 v h) b84 (neg2 b89) b34 b5 (neg2 b71) b36
  have b47 : ¬ v 47 := u5x1 (d12640 v h) (neg2 b40) (neg2 b43) (neg2 b7) b36
  have b75 : ¬ v 75 := u5x2 h.g42.c7553 (neg2 b70) b47 b84 (neg2 b89)
  have b77 : v 77 := u5x2 h.g41.c7544 (neg2 b70) b47 b84 (neg2 b89)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b14 : v 14 := u4x0 h.g46.c8100 (neg2 b77) b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b12 : ¬ v 12 := u4x0 h.g1.c188 (neg2 b33) (neg2 b14) (neg2 b35)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b22 : v 22 := u5x1 h.g12.c2491 (neg2 b71) b26 b27 b68
  have b8 : v 8 := u5x1 h.g9.c1195 (neg2 b71) b12 b13 b68
  exact u4x4 h.g1.c153 (neg2 b8) (neg2 b22) (neg2 b14) (neg2 b28)

theorem d12643 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 84 ∨ v 34 ∨ ¬ v 71 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b54 : v 54 := u5x2 h.g20.c3633 (neg2 b71) b36 (neg2 b62) b42
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  exact u5x5 h.g43.c7796 (neg2 b54) b34 (neg2 b76) b82 (neg2 b90)

theorem d12644 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 5 ∨ ¬ v 71 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b84 : v 84 := u7x0 (d12642 v h) (neg2 b6) b5 (neg2 b71) (neg2 b35) b49 b36
  have b47 : v 47 := u6x0 (d12643 v h) (neg2 b84) b34 (neg2 b71) b49 b36
  have b40 : ¬ v 40 := u5x0 (d12640 v h) (neg2 b47) (neg2 b43) (neg2 b7) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  exact u4x4 h.g47.c8307 (neg2 b55) b42 b75 b49

theorem d12645 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 68 ∨ v 5 ∨ ¬ v 71 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : ¬ v 40 := u5x0 (d12640 v h) (neg2 b47) (neg2 b43) (neg2 b7) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  exact u4x4 h.g18.c3473 (neg2 b90) b34 b56 (neg2 b68)

theorem d12646 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 5 ∨ ¬ v 71 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : ¬ v 6 := u6x0 (d12644 v h) b5 (neg2 b71) (neg2 b35) b49 b36
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b47 : ¬ v 47 := u6x0 (d12645 v h) (neg2 b68) b5 (neg2 b71) b49 b36
  have b64 : ¬ v 64 := u4x1 (d11735 v h) (neg2 b71) b5 b6
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b89 : v 89 := u7x0 (d10652 v h) (neg2 b71) b34 b49 b42 b36 b5
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b84 : ¬ v 84 := u6x1 (d12643 v h) b47 b34 (neg2 b71) b49 b36
  have b62 : ¬ v 62 := u9x0 (d10311 v h) b42 b84 (neg2 b41) b64 b49 b36 (neg2 b48) (neg2 b70)
  have b29 : v 29 := u9x6 (d10307 v h) b47 b62 b84 b64 b49 b6 b36 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b77 : v 77 := u5x2 h.g41.c7544 (neg2 b70) b47 b84 (neg2 b89)
  have b57 : v 57 := u7x4 (d12543 v h) (neg2 b77) b49 (neg2 b29) b64 (neg2 b35) b42
  exact u4x4 (d11629 v h) (neg2 b57) (neg2 b71) b90 b36

theorem d12647 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 62 ∨ ¬ v 70 ∨ v 49 ∨ v 6 ∨ v 64 ∨ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : v 84 := u9x2 (d10307 v h) b47 b62 b64 b49 b6 b29 b36 (neg2 b70)
  exact u4x4 h.g26.c4485 (neg2 b84) b49 b47 b62

theorem d12648 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 71 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d12644 v h) b5 (neg2 b71) (neg2 b35) b49 b36
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b64 : ¬ v 64 := u4x1 (d11735 v h) (neg2 b71) b5 b6
  have b47 : ¬ v 47 := u6x0 (d12645 v h) (neg2 b68) b5 (neg2 b71) b49 b36
  have b34 : v 34 := u6x0 (d12646 v h) b5 (neg2 b71) (neg2 b35) b49 b36
  have b40 : ¬ v 40 := u4x2 (d11418 v h) (neg2 b7) (neg2 b34) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  exact u8x8 (d12647 v h) b29 b62 (neg2 b70) b49 b6 b64 b47 b36

theorem d12649 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ ¬ v 71 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b34 : v 34 := u6x2 (d12643 v h) b47 (neg2 b84) (neg2 b71) b49 b36
  exact u3x3 (d11441 v h) (neg2 b34) (neg2 b40) (neg2 b48)

theorem d12650 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 89 ∨ ¬ v 61 ∨ ¬ v 57 ∨ v 33 ∨ ¬ v 71 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u4x3 h.g15.c3055 b29 b33 (neg2 b61)
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  exact u4x4 (d11654 v h) (neg2 b57) (neg2 b71) (neg2 b64) b54

theorem d12651 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b5 : v 5 := u5x0 (d12648 v h) (neg2 b71) (neg2 b35) b49 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b47 : v 47 := u5x0 (d12649 v h) b33 (neg2 b71) b49 b36
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b40 : ¬ v 40 := u5x0 (d12640 v h) (neg2 b47) (neg2 b43) (neg2 b7) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b61 : v 61 := u5x3 h.g20.c3648 (neg2 b71) b36 b40 b42
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b29 : v 29 := u7x0 (d12650 v h) b89 (neg2 b61) (neg2 b57) b33 (neg2 b71) b36
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b68 : ¬ v 68 := u5x4 h.g18.c3488 (neg2 b90) b34 b33 (neg2 b61)
  have b69 : v 69 := u4x1 (d11572 v h) (neg2 b57) (neg2 b78) b55
  have b54 : v 54 := u4x3 (d11645 v h) (neg2 b57) (neg2 b71) b68
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b45 : ¬ v 45 := u7x0 (d12094 v h) (neg2 b29) b89 (neg2 b54) (neg2 b43) (neg2 b48) (neg2 b41)
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b77 : v 77 := u4x2 h.g34.c6411 (neg2 b70) b45 b84
  exact u4x4 h.g49.c8532 (neg2 b63) b49 (neg2 b77) b42

theorem d12652 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 89 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 40 ∨ v 34 ∨ v 33 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : v 82 := u4x2 h.g43.c7804 (neg2 b54) b34 b89
  have b45 : ¬ v 45 := u7x0 (d12094 v h) (neg2 b29) b89 (neg2 b54) (neg2 b43) (neg2 b48) (neg2 b41)
  have b83 : ¬ v 83 := u4x2 h.g43.c7807 (neg2 b54) b34 b89
  have b69 : v 69 := u5x4 h.g17.c3259 (neg2 b82) b33 (neg2 b54) b62
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b85 : ¬ v 85 := u4x0 (d12499 v h) b49 (neg2 b69) b36
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b77 : ¬ v 77 := u4x2 h.g49.c8532 (neg2 b63) b49 b42
  have b31 : v 31 := u4x2 h.g34.c6240 (neg2 b63) b45 b83
  have b84 : v 84 := u4x3 h.g34.c6411 (neg2 b70) b45 b77
  have b38 : v 38 := u4x3 h.g34.c6417 (neg2 b70) b45 b77
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b30 : ¬ v 30 := u7x0 (d11473 v h) (neg2 b31) (neg2 b38) b85 b71 (neg2 b35) (neg2 b7)
  have b37 : v 37 := u4x1 h.g32.c5380 (neg2 b55) b30 b89
  have b44 : v 44 := u4x1 h.g32.c5592 (neg2 b63) b30 b83
  exact u4x4 h.g4.c430 (neg2 b37) (neg2 b44) (neg2 b41) (neg2 b48)

theorem d12653 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 54 ∨ ¬ v 29 ∨ v 40 ∨ v 34 ∨ ¬ v 5 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g47.c8316 (neg2 b55) b42 b49
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b78 : v 78 := u4x2 h.g42.c7571 b6 b71 (neg2 b90)
  have b68 : ¬ v 68 := u5x4 h.g18.c3488 (neg2 b90) b34 b33 (neg2 b61)
  have b76 : ¬ v 76 := u5x0 h.g5.c661 b6 b54 (neg2 b57) b68
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b19 : v 19 := u7x0 (d12486 v h) (neg2 b84) (neg2 b29) b69 (neg2 b78) b62 (neg2 b35)
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g12.c2340 (neg2 b90) b20 b56 b21

theorem d12654 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 54 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 40 ∨ v 34 ∨ v 33 ∨ ¬ v 5 ∨ v 71 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  have b68 : ¬ v 68 := u4x3 h.g16.c3113 b31 b33 b34
  have b85 : v 85 := u4x3 h.g33.c5794 b3 b71 b38
  have b76 : ¬ v 76 := u5x0 h.g5.c661 b6 b54 (neg2 b57) b68
  exact u4x4 (d11636 v h) b76 (neg2 b57) (neg2 b85) b36

theorem d12655 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 43 ∨ ¬ v 29 ∨ v 40 ∨ v 34 ∨ ¬ v 5 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b84 : ¬ v 84 := u9x0 (d12653 v h) b54 (neg2 b29) b40 b34 (neg2 b5) (neg2 b35) b49 b36
  have b45 : ¬ v 45 := u10x0 (d12654 v h) b54 (neg2 b43) (neg2 b29) b40 b34 b33 (neg2 b5) b71 b36
  have b77 : v 77 := u4x2 h.g34.c6411 (neg2 b70) b45 b84
  have b31 : v 31 := u4x2 h.g34.c6429 (neg2 b70) b45 b84
  have b55 : ¬ v 55 := u4x0 h.g47.c8316 b42 (neg2 b77) b49
  have b85 : ¬ v 85 := u5x4 (d9286 v h) b49 b42 (neg2 b77) b36
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b14 : v 14 := u4x0 h.g46.c8100 (neg2 b77) b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  have b10 : ¬ v 10 := u4x0 h.g1.c183 (neg2 b31) (neg2 b14) (neg2 b35)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b66 : ¬ v 66 := u5x0 h.g41.c7453 b19 b33 b84 b91
  have b59 : ¬ v 59 := u4x2 h.g10.c1759 b15 b19 b64
  exact u4x4 h.g8.c1135 b10 b12 b59 b66

theorem d12656 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 29 ∨ v 40 ∨ v 34 ∨ ¬ v 5 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b54 : v 54 := u9x0 (d12655 v h) (neg2 b43) (neg2 b29) b40 b34 (neg2 b5) (neg2 b35) b49 b36
  have b89 : v 89 := u10x1 (d12652 v h) (neg2 b54) (neg2 b43) (neg2 b29) b40 b34 b33 (neg2 b35) b49 b36
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b50 : ¬ v 50 := u5x2 h.g5.c667 (neg2 b76) b6 b61 b68
  exact u4x4 h.g12.c2394 b22 b50 b27 b28

theorem d12657 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 62 ∨ v 71 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b55 : ¬ v 55 := u4x0 h.g47.c8316 b42 (neg2 b77) b49
  have b85 : ¬ v 85 := u5x4 (d9286 v h) b49 b42 (neg2 b77) b36
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  exact u4x4 h.g42.c7570 b6 b71 b78 b85

theorem d12658 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 34 ∨ ¬ v 5 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b43 : v 43 := u6x0 (d12657 v h) b6 b62 b71 b49 b36
  have b29 : ¬ v 29 := u8x1 (d12656 v h) (neg2 b43) b40 b34 (neg2 b5) (neg2 b35) b49 b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b55 : ¬ v 55 := u7x1 (d12089 v h) b29 b6 b33 b40 b34 b36
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  exact u4x4 (d11569 v h) (neg2 b64) b62 (neg2 b78) b55

theorem d12659 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 5 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u6x0 (d12658 v h) b34 (neg2 b5) (neg2 b35) b49 b36
  have b41 : v 41 := u6x2 (d11533 v h) b36 b33 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u6x0 (d10247 v h) b33 (neg2 b5) (neg2 b48) (neg2 b41) (neg2 b70)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b89 : v 89 := u5x4 h.g43.c7696 (neg2 b50) b6 b34 b82
  exact u4x4 h.g18.c3464 (neg2 b89) b33 b34 (neg2 b68)

theorem d12660 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b34 : v 34 := u5x0 (d12659 v h) (neg2 b5) (neg2 b35) b49 b36
  have b40 : ¬ v 40 := u4x2 (d11418 v h) (neg2 b7) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b43 : v 43 := u6x0 (d12657 v h) b6 b62 b71 b49 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b68 : ¬ v 68 := u5x4 h.g16.c3161 (neg2 b78) b29 b33 b62
  have b69 : v 69 := u5x4 h.g16.c3160 (neg2 b78) b29 b33 b62
  have b91 : v 91 := u6x1 (d12561 v h) b29 (neg2 b78) b33 b62 b36
  have b89 : ¬ v 89 := u4x3 h.g41.c7541 (neg2 b69) b40 b33
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d12661 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : ¬ v 40 := u4x2 (d11418 v h) (neg2 b7) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b43 : v 43 := u6x0 (d12657 v h) b6 b62 b71 b49 b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  exact u4x4 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b34) (neg2 b48)

theorem d12662 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u4x0 (d12661 v h) (neg2 b35) b49 b36
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b77 : ¬ v 77 := u5x2 (d9286 v h) b49 b42 b36 (neg2 b85)
  have b69 : ¬ v 69 := u4x2 (d12499 v h) (neg2 b85) b49 b36
  have b64 : ¬ v 64 := u4x1 (d11588 v h) (neg2 b85) b36 b77
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b78 : ¬ v 78 := u4x1 (d11576 v h) b62 b69 b5
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b90 : v 90 := u5x4 h.g39.c7216 (neg2 b57) b5 b33 b40
  have b6 : v 6 := u4x0 h.g42.c7571 b71 b78 (neg2 b90)
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b55 : ¬ v 55 := u6x0 (d11607 v h) b42 b54 b36 b68 (neg2 b85)
  have b20 : v 20 := u4x1 h.g11.c1960 (neg2 b76) b54 b68
  have b27 : v 27 := u4x1 h.g13.c2608 (neg2 b76) b54 b68
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b19 : ¬ v 19 := u4x0 h.g2.c313 (neg2 b47) (neg2 b20) (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c299 (neg2 b43) (neg2 b20) (neg2 b48)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b59 : ¬ v 59 := u4x2 h.g10.c1759 b15 b19 b64
  have b24 : v 24 := u4x0 h.g12.c2460 b26 b59 b28
  exact u4x4 h.g3.c371 (neg2 b24) (neg2 b45) (neg2 b27) (neg2 b48)

theorem d12663 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 62 ∨ ¬ v 6 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u4x0 (d12662 v h) (neg2 b35) b49 b36
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u6x2 (d11498 v h) b42 (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u5x1 (d12640 v h) (neg2 b40) (neg2 b43) (neg2 b7) b36
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b69 : v 69 := u4x2 (d11576 v h) b62 (neg2 b78) b5
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b85 : ¬ v 85 := u4x0 (d12499 v h) b49 (neg2 b69) b36
  have b32 : ¬ v 32 := u7x0 (d10647 v h) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  exact u4x4 h.g38.c7077 (neg2 b70) b46 b32 b84

theorem d12664 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 6 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : v 40 := u4x0 (d12662 v h) (neg2 b35) b49 b36
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : ¬ v 43 := u6x0 (d12663 v h) b62 (neg2 b6) (neg2 b35) b49 b36
  have b47 : v 47 := u6x0 (d10326 v h) b62 b71 b43 b5 (neg2 b70)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b85 : ¬ v 85 := u5x4 (d9286 v h) b49 b42 (neg2 b77) b36
  have b78 : ¬ v 78 := u7x2 (d10637 v h) b62 b41 b49 b43 b36 b5
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d12665 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 82 ∨ v 47 ∨ ¬ v 41 ∨ ¬ v 76 ∨ v 77 ∨ v 55 ∨ ¬ v 50 ∨ ¬ v 6 ∨ ¬ v 40 ∨ v 34 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 7 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b39 : v 39 := u6x0 (d11475 v h) b85 b71 b77 (neg2 b6) (neg2 b48)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b81 : ¬ v 81 := u4x3 h.g38.c7062 (neg2 b70) b46 b77
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b75 : v 75 := u5x2 h.g35.c6519 (neg2 b50) b4 b82 b46
  have b32 : v 32 := u5x2 h.g35.c6537 (neg2 b50) b4 b82 b46
  have b28 : v 28 := u4x1 h.g14.c2823 (neg2 b84) b55 (neg2 b60)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b33 : ¬ v 33 := u7x1 (d10647 v h) (neg2 b32) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  have b30 : ¬ v 30 := u7x0 (d11477 v h) (neg2 b32) (neg2 b39) b85 b71 (neg2 b35) (neg2 b7)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b68 : ¬ v 68 := u4x3 h.g15.c3086 b30 b33 b34
  have b90 : ¬ v 90 := u4x3 h.g43.c7661 b27 (neg2 b76) b81
  have b54 : v 54 := u5x2 h.g13.c2605 (neg2 b76) b27 (neg2 b60) b68
  have b37 : v 37 := u4x2 h.g32.c5542 (neg2 b61) b30 b90
  have b44 : v 44 := u4x3 h.g32.c5349 (neg2 b54) b30 b82
  exact u4x4 h.g4.c430 (neg2 b37) (neg2 b44) (neg2 b41) (neg2 b48)

theorem d12666 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 33 ∨ ¬ v 56 ∨ v 82 ∨ v 77 ∨ ¬ v 40 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b32 : v 32 := u4x2 h.g36.c6699 (neg2 b56) b46 b82
  exact u4x4 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33) (neg2 b40)

theorem d12667 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : v 40 := u4x0 (d12662 v h) (neg2 b35) b49 b36
  have b34 : ¬ v 34 := u4x0 (d12661 v h) (neg2 b35) b49 b36
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u5x0 (d12664 v h) (neg2 b6) (neg2 b35) b49 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b41 : v 41 := u6x2 (d11498 v h) b42 (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u5x1 (d12640 v h) (neg2 b40) (neg2 b43) (neg2 b7) b36
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b85 : v 85 := u15x0 (d12665 v h) b82 b47 (neg2 b41) (neg2 b76) b77 b55 (neg2 b50) (neg2 b6) (neg2 b40) b34 b71 (neg2 b35) (neg2 b7) (neg2 b48)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b56 : v 56 := u5x2 h.g21.c3822 (neg2 b85) b36 (neg2 b62) b42
  have b69 : ¬ v 69 := u4x2 (d12499 v h) (neg2 b85) b49 b36
  have b64 : ¬ v 64 := u4x1 (d11588 v h) (neg2 b85) b36 b77
  have b33 : v 33 := u9x5 (d11470 v h) (neg2 b85) (neg2 b50) b36 b55 b77 b47 b34 (neg2 b70)
  have b75 : v 75 := u4x0 (d11719 v h) (neg2 b50) (neg2 b85) b36
  have b57 : ¬ v 57 := u4x0 (d11656 v h) b69 b5 (neg2 b78)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b46 : v 46 := u7x0 (d12666 v h) (neg2 b33) (neg2 b56) b82 b77 (neg2 b40) (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b53 : v 53 := u4x1 h.g20.c3606 b39 (neg2 b62) b42
  have b90 : v 90 := u4x3 h.g37.c6838 (neg2 b61) b32 b39
  have b22 : v 22 := u4x0 h.g12.c2395 (neg2 b53) b57 b64
  have b27 : v 27 := u5x1 h.g43.c7778 (neg2 b53) b34 b82 (neg2 b90)
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d12668 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b6 : ¬ v 6 := u4x0 (d12667 v h) (neg2 b35) b49 b36
  have b40 : v 40 := u4x0 (d12662 v h) (neg2 b35) b49 b36
  have b34 : ¬ v 34 := u4x0 (d12661 v h) (neg2 b35) b49 b36
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b69 : v 69 := u7x0 (d11667 v h) b55 b5 (neg2 b76) b6 b71 (neg2 b50)
  have b83 : ¬ v 83 := u4x0 h.g17.c3284 b34 b55 (neg2 b68)
  have b47 : ¬ v 47 := u5x1 (d12640 v h) (neg2 b40) (neg2 b43) (neg2 b7) b36
  have b85 : ¬ v 85 := u4x0 (d12499 v h) b49 (neg2 b69) b36
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b56 : v 56 := u4x2 h.g22.c3984 (neg2 b91) b42 (neg2 b62)
  have b89 : v 89 := u5x4 h.g43.c7687 (neg2 b50) b6 (neg2 b76) b82
  have b90 : ¬ v 90 := u5x4 h.g43.c7697 (neg2 b50) b6 b34 b82
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b33 : v 33 := u4x1 h.g18.c3464 (neg2 b89) b34 (neg2 b68)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b32 : ¬ v 32 := u7x0 (d10647 v h) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  exact u4x4 h.g36.c6832 (neg2 b61) b32 b83 b90

theorem d12669 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d12651 v h) (neg2 b35) b49 b36
  have b5 : ¬ v 5 := u4x0 (d12660 v h) (neg2 b35) b49 b36
  have b40 : v 40 := u4x0 (d12662 v h) (neg2 b35) b49 b36
  have b6 : ¬ v 6 := u4x0 (d12667 v h) (neg2 b35) b49 b36
  have b62 : ¬ v 62 := u4x0 (d12668 v h) (neg2 b35) b49 b36
  have b43 : v 43 := u6x0 (d12657 v h) b6 b62 b71 b49 b36
  have b41 : v 41 := u6x2 (d11498 v h) b42 (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  have b47 : ¬ v 47 := u5x1 (d12640 v h) (neg2 b40) (neg2 b43) (neg2 b7) b36
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b84 : ¬ v 84 := u4x0 h.g26.c4485 b49 b47 b62
  have b69 : v 69 := u4x0 (d11665 v h) (neg2 b78) b5 b6
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b85 : ¬ v 85 := u4x0 (d12499 v h) b49 (neg2 b69) b36
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b56 : ¬ v 56 := u4x0 h.g47.c8343 b49 (neg2 b77) b42
  have b32 : ¬ v 32 := u7x0 (d10647 v h) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : v 39 := u4x1 h.g38.c7054 (neg2 b69) b32 b91
  exact u4x4 h.g4.c437 (neg2 b39) (neg2 b46) (neg2 b41) (neg2 b48)

theorem d12670 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : v 7 := u3x0 (d12639 v h) b49 b36
  have b35 : ¬ v 35 := u3x0 (d12669 v h) b49 b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b43 : v 43 := u5x3 (d9772 v h) b42 b35 b49 (neg2 b70)
  have b84 : ¬ v 84 := u5x3 (d9761 v h) b49 b35 b42 (neg2 b70)
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b85 : ¬ v 85 := u5x0 h.g21.c3819 b36 b56 b63 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b47 : v 47 := u4x1 h.g41.c7545 (neg2 b70) b77 b84
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b40 : ¬ v 40 := u5x0 (d12640 v h) (neg2 b47) (neg2 b43) (neg2 b7) b36
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b6 : v 6 := u4x0 h.g42.c7570 b71 b78 b85
  exact u6x6 (d10655 v h) (neg2 b46) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)

theorem d12671 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 71 ∨ v 40 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b78 : v 78 := u4x2 h.g42.c7570 b6 b71 b85
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b43 : v 43 := u5x1 h.g25.c4322 (neg2 b78) b47 b62 (neg2 b70)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b50 : ¬ v 50 := u5x0 h.g43.c7679 b6 b75 b82 (neg2 b90)
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b46 : v 46 := u4x1 h.g36.c6681 (neg2 b56) b75 b82
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d12672 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 85 ∨ v 40 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b63 : v 63 := u5x3 h.g21.c3837 (neg2 b85) b36 b40 b42
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b45 : v 45 := u4x0 h.g23.c4082 b47 (neg2 b63) (neg2 b70)
  have b43 : v 43 := u4x0 h.g23.c4028 b47 (neg2 b63) (neg2 b70)
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b59 : v 59 := u4x2 h.g19.c3594 b38 b40 b42
  have b54 : ¬ v 54 := u4x1 h.g15.c3105 b31 b34 b35
  have b68 : ¬ v 68 := u4x0 h.g34.c6379 b31 b38 b91
  have b21 : v 21 := u4x1 h.g11.c1986 (neg2 b77) b54 (neg2 b59)
  exact u6x6 (d9443 v h) b54 (neg2 b76) (neg2 b63) b68 (neg2 b21) (neg2 b49)

theorem d12673 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 90 ∨ ¬ v 47 ∨ ¬ v 29 ∨ v 35 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  exact u4x4 h.g18.c3492 (neg2 b90) b34 b33 b35

theorem d12674 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 85 ∨ v 40 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u5x0 (d12672 v h) (neg2 b85) b40 b35 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b63 : v 63 := u5x3 h.g21.c3837 (neg2 b85) b36 b40 b42
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b43 : ¬ v 43 := u6x0 (d12673 v h) (neg2 b90) (neg2 b47) (neg2 b29) b35 (neg2 b48)
  have b56 : ¬ v 56 := u4x1 h.g23.c4019 b43 (neg2 b63) (neg2 b70)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b34 : v 34 := u5x1 h.g18.c3471 (neg2 b90) b56 (neg2 b61) b35
  have b7 : v 7 := u4x3 (d11563 v h) (neg2 b57) (neg2 b85) b56
  have b75 : v 75 := u4x0 (d11719 v h) (neg2 b50) (neg2 b85) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  exact u5x5 h.g41.c7504 (neg2 b68) b33 (neg2 b75) b40 b91

theorem d12675 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 40 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b47 : v 47 := u5x0 (d12672 v h) (neg2 b85) b40 b35 b36
  have b77 : ¬ v 77 := u5x0 (d12674 v h) (neg2 b85) b40 b35 b36
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b84 : ¬ v 84 := u5x0 h.g17.c3328 b35 b33 b34 b69
  have b32 : v 32 := u4x0 h.g16.c3141 b33 b34 b35
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  exact u4x4 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32) (neg2 b46)

theorem d12676 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 40 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b85 : ¬ v 85 := u4x0 (d12675 v h) b40 b35 b36
  have b71 : v 71 := u5x1 (d12671 v h) b85 b40 b35 b36
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b29 : ¬ v 29 := u6x3 (d12673 v h) (neg2 b43) (neg2 b90) (neg2 b47) b35 (neg2 b48)
  have b68 : v 68 := u4x2 (d11634 v h) (neg2 b57) (neg2 b71) b5
  exact u4x4 h.g31.c5083 (neg2 b68) b29 b36 b91

theorem d12677 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3546 b36 b40 b42
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b85 : ¬ v 85 := u4x0 (d12675 v h) b40 b35 b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b71 : v 71 := u5x1 (d12671 v h) b85 b40 b35 b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b61 : v 61 := u5x3 h.g20.c3648 (neg2 b71) b36 b40 b42
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b47 : ¬ v 47 := u4x0 (d12676 v h) b40 b35 b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b50 : ¬ v 50 := u5x0 h.g43.c7679 b6 b75 b82 (neg2 b90)
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  have b34 : ¬ v 34 := u4x2 h.g3.c404 (neg2 b29) (neg2 b43) (neg2 b48)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b46 : v 46 := u4x1 h.g36.c6681 (neg2 b56) b75 b82
  have b68 : v 68 := u4x2 (d11645 v h) (neg2 b57) (neg2 b71) b54
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  exact u4x4 h.g37.c7027 (neg2 b68) b32 b39 b91

theorem d12678 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b69 : ¬ v 69 := u4x1 (d12383 v h) (neg2 b71) b35 b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b64 : ¬ v 64 := u4x0 (d11700 v h) (neg2 b71) b36 b91
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b41 : v 41 := u6x2 (d11447 v h) (neg2 b49) (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b5 : v 5 := u4x2 (d11665 v h) b69 (neg2 b78) b6
  have b55 : v 55 := u4x3 (d11575 v h) b69 (neg2 b78) b6
  have b50 : ¬ v 50 := u4x3 (d11666 v h) b69 (neg2 b78) b6
  have b62 : ¬ v 62 := u4x2 h.g19.c3534 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b61 : v 61 := u5x3 h.g20.c3639 (neg2 b71) b36 (neg2 b55) b42
  have b21 : ¬ v 21 := u8x0 (d12447 v h) b69 (neg2 b43) (neg2 b7) b62 (neg2 b5) (neg2 b78) (neg2 b49)
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b54 : ¬ v 54 := u5x2 h.g18.c3480 (neg2 b90) b34 (neg2 b61) b35
  have b77 : ¬ v 77 := u9x2 (d11064 v h) b21 b54 (neg2 b33) (neg2 b55) b35 b83 (neg2 b40) b42
  have b26 : ¬ v 26 := u7x0 (d11068 v h) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b22 : v 22 := u5x1 h.g13.c2674 (neg2 b78) b26 b62 b69
  exact u4x4 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b28) (neg2 b49)

theorem d12679 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 85 ∨ ¬ v 41 ∨ ¬ v 7 ∨ v 71 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d12680 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 46 ∨ v 54 ∨ ¬ v 56 ∨ ¬ v 33 ∨ ¬ v 90 ∨ v 47 ∨ ¬ v 40 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b81 : ¬ v 81 := u5x0 h.g26.c4403 b46 b47 b62 (neg2 b70)
  have b77 : v 77 := u7x4 (d12666 v h) b46 (neg2 b33) (neg2 b56) b82 (neg2 b40) (neg2 b70)
  have b28 : v 28 := u4x1 h.g13.c2634 (neg2 b77) b54 (neg2 b60)
  have b27 : v 27 := u4x0 h.g43.c7670 b34 b81 (neg2 b90)
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d12681 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 54 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3795 b42 b54 (neg2 b62)
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  exact u4x4 h.g41.c7545 (neg2 b70) b47 b77 b84

theorem d12683 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b33 : v 33 := u4x2 h.g18.c3492 (neg2 b90) b34 b35
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b62 : ¬ v 62 := u5x0 (d12681 v h) b54 b47 b35 b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b46 : v 46 := u9x1 (d12680 v h) b62 b54 (neg2 b56) (neg2 b33) (neg2 b90) b47 (neg2 b40) b36
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b53 : v 53 := u4x1 h.g16.c3123 b32 b34 b35
  have b27 : v 27 := u5x1 h.g43.c7778 (neg2 b53) b34 b82 (neg2 b90)
  have b28 : ¬ v 28 := u4x2 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b49)
  have b25 : ¬ v 25 := u4x0 h.g3.c374 (neg2 b46) (neg2 b27) (neg2 b48)
  have b88 : v 88 := u4x3 h.g46.c8161 b28 b35 b42
  exact u5x5 h.g35.c6617 (neg2 b53) b25 b32 b82 (neg2 b88)

theorem d12684 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 29 ∨ ¬ v 43 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : ¬ v 90 := u6x0 (d12683 v h) (neg2 b29) (neg2 b43) b47 b35 b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b71 : ¬ v 71 := u6x0 (d12678 v h) (neg2 b29) (neg2 b43) b47 b35 b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b54 : ¬ v 54 := u4x1 h.g16.c3132 b32 b34 b35
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b57 : v 57 := u4x2 h.g19.c3531 b36 (neg2 b55) b42
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b7 : v 7 := u5x1 h.g48.c8374 (neg2 b57) b35 (neg2 b84) b90
  exact u6x6 (d12679 v h) (neg2 b46) b85 (neg2 b41) (neg2 b7) b71 b36

theorem d12685 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 43 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : ¬ v 90 := u6x0 (d12683 v h) (neg2 b29) (neg2 b43) b47 b35 b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b46 : ¬ v 46 := u6x0 (d12684 v h) (neg2 b29) (neg2 b43) b47 b35 b36
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g24.c4109 b46 b47 (neg2 b70)
  have b81 : ¬ v 81 := u5x0 h.g26.c4403 b46 b47 b62 (neg2 b70)
  have b74 : ¬ v 74 := u5x0 h.g24.c4214 b46 b47 b61 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g36.c6681 b46 b75 b82
  have b28 : v 28 := u5x1 h.g48.c8458 (neg2 b60) b35 b42 b90
  have b26 : v 26 := u4x0 h.g39.c7167 b74 b81 b47
  have b85 : ¬ v 85 := u5x0 h.g21.c3819 b36 b56 b63 b42
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g3.c363 (neg2 b43) (neg2 b28) (neg2 b49)
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b88 : v 88 := u4x3 h.g42.c7651 b27 b74 b81
  have b76 : v 76 := u5x2 h.g29.c4849 (neg2 b60) b22 b36 b90
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g0.c62 (neg2 b26) (neg2 b7) (neg2 b28)
  have b39 : v 39 := u5x1 h.g22.c3900 (neg2 b88) b56 b63 b42
  have b32 : v 32 := u5x1 h.g18.c3414 (neg2 b88) b56 b63 b35
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b68 : v 68 := u5x4 h.g5.c676 (neg2 b76) b6 b5 b61
  have b33 : ¬ v 33 := u4x2 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b40)
  have b84 : v 84 := u11x3 (d9500 v h) b33 b83 b34 b35 (neg2 b39) (neg2 b29) b62 (neg2 b43) (neg2 b32) b36
  exact u5x5 h.g17.c3329 (neg2 b84) b35 b33 b34 (neg2 b68)

theorem d12686 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b62 : ¬ v 62 := u5x0 (d12681 v h) b54 b47 b35 b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b90 : ¬ v 90 := u5x4 h.g43.c7697 (neg2 b50) b6 b34 b82
  have b55 : v 55 := u5x2 h.g16.c3150 (neg2 b78) b29 b34 b35
  have b57 : ¬ v 57 := u4x0 (d11625 v h) b90 b29 b36
  exact u4x4 h.g19.c3531 b36 (neg2 b55) b57 b42

theorem d12687 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u4x0 (d12686 v h) b47 b35 b36
  have b43 : ¬ v 43 := u5x1 (d12685 v h) (neg2 b29) b47 b35 b36
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b7 : v 7 := u5x1 h.g48.c8368 (neg2 b57) (neg2 b77) b42 b90
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b78 : ¬ v 78 := u5x0 h.g25.c4322 b43 b47 b62 (neg2 b70)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b56 : ¬ v 56 := u4x0 h.g28.c4743 b43 b75 b36
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  exact u5x5 h.g21.c3819 (neg2 b85) b36 b56 b63 b42

theorem d12688 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u4x0 (d12686 v h) b47 b35 b36
  have b43 : ¬ v 43 := u5x1 (d12685 v h) (neg2 b29) b47 b35 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b90 : v 90 := u4x0 (d12687 v h) b47 b35 b36
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b62 : ¬ v 62 := u5x0 (d12681 v h) b54 b47 b35 b36
  have b7 : v 7 := u4x1 h.g5.c690 (neg2 b77) b54 (neg2 b57)
  have b78 : ¬ v 78 := u5x0 h.g25.c4322 b43 b47 b62 (neg2 b70)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  exact u4x4 h.g42.c7580 b6 (neg2 b76) b78 (neg2 b90)

theorem d12689 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b47 : v 47 := u3x0 (d12688 v h) b35 b36
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b6 : v 6 := u4x0 h.g42.c7595 b34 b41 (neg2 b90)
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b12 : ¬ v 12 := u4x0 h.g2.c229 (neg2 b47) (neg2 b13) (neg2 b48)
  have b14 : ¬ v 14 := u4x2 h.g2.c231 (neg2 b13) (neg2 b48) (neg2 b49)
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b57 : ¬ v 57 := u4x1 (d11577 v h) (neg2 b50) b7 (neg2 b85)
  have b8 : v 8 := u4x0 h.g8.c1110 b12 b57 b14
  exact u4x4 h.g1.c215 (neg2 b8) (neg2 b43) (neg2 b13) (neg2 b48)

theorem d12690 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : ¬ v 90 := u3x0 (d12689 v h) b35 b36
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b47 : v 47 := u3x0 (d12688 v h) b35 b36
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b6 : v 6 := u4x2 (d11578 v h) (neg2 b50) (neg2 b85) b7
  have b78 : ¬ v 78 := u4x2 (d11586 v h) (neg2 b50) b62 b7
  have b5 : v 5 := u5x2 (d11621 v h) b78 (neg2 b89) (neg2 b85) b36
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d12691 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u3x0 (d12677 v h) b35 b36
  have b34 : ¬ v 34 := u3x0 (d11441 v h) (neg2 b40) (neg2 b48)
  have b47 : v 47 := u3x0 (d12688 v h) b35 b36
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3537 b36 b41 b42
  have b90 : ¬ v 90 := u3x0 (d12689 v h) b35 b36
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b7 : v 7 := u3x0 (d12690 v h) b35 b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u6x1 (d11447 v h) (neg2 b49) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b89 : v 89 := u5x4 h.g43.c7702 (neg2 b50) b6 b34 b41
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  exact u4x4 h.g38.c7085 b5 b71 b78 (neg2 b89)

theorem d12692 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 5 ∨ v 6 ∨ v 43 ∨ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b75 : v 75 := u4x1 (d11722 v h) (neg2 b50) b43 b36
  have b68 : v 68 := u5x4 h.g5.c646 (neg2 b75) b5 (neg2 b50) b6
  have b89 : ¬ v 89 := u4x0 h.g18.c3464 b33 b34 (neg2 b68)
  have b82 : ¬ v 82 := u4x0 h.g17.c3275 b33 b34 (neg2 b68)
  exact u5x5 h.g43.c7696 (neg2 b50) b6 b34 b82 b89

theorem d12693 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 43 ∨ ¬ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b50 : ¬ v 50 := u6x0 (d12692 v h) b5 b6 b43 b33 b36
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b85 : ¬ v 85 := u5x0 h.g21.c3837 b36 b40 b63 b42
  exact u4x4 h.g38.c7090 b5 b71 b40 b85

theorem d12694 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 7 ∨ v 43 ∨ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u4x0 (d11578 v h) (neg2 b85) b6 b7
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  exact u9x9 (d10251 v h) b43 b50 b6 b36 b33 (neg2 b48) (neg2 b41) b7 (neg2 b70)

theorem d12695 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b7 : ¬ v 7 := u4x0 (d12693 v h) b43 (neg2 b47) b36
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b6 : v 6 := u5x0 (d12694 v h) b7 b43 b33 b36
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b57 : ¬ v 57 := u4x0 (d11651 v h) b5 b7 (neg2 b85)
  have b56 : ¬ v 56 := u4x1 h.g23.c4019 b43 (neg2 b63) (neg2 b70)
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b41 : v 41 := u5x3 h.g21.c3825 (neg2 b85) b36 b56 b42
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d12696 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b43 : v 43 := u3x0 (d12695 v h) (neg2 b47) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b40 : v 40 := u6x0 (d12515 v h) b29 (neg2 b71) b7 b33 b36
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b54 : v 54 := u7x1 (d10768 v h) (neg2 b71) b7 b41 b33 b29 b36
  exact u4x4 h.g43.c7811 (neg2 b54) b34 b41 (neg2 b90)

theorem d12697 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b43 : v 43 := u3x0 (d12695 v h) (neg2 b47) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b7 : v 7 := u3x0 (d12696 v h) (neg2 b47) b36
  have b40 : ¬ v 40 := u5x0 (d12640 v h) (neg2 b47) (neg2 b43) (neg2 b7) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  exact u4x4 h.g38.c7108 b5 b33 b40 b85

theorem d12698 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 85 ∨ v 33 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b91 : v 91 := u4x1 (d11709 v h) (neg2 b64) b36 b29
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  exact u5x5 h.g47.c8303 (neg2 b55) b42 b75 (neg2 b84) (neg2 b91)

theorem d12699 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 33 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4241 b47 b61 (neg2 b70)
  have b29 : v 29 := u5x0 (d12698 v h) b85 b33 b6 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b62 : v 62 := u5x3 h.g25.c4322 (neg2 b78) b43 b47 (neg2 b70)
  have b50 : ¬ v 50 := u4x0 (d11722 v h) b75 b43 b36
  exact u4x4 h.g19.c3525 b36 b50 (neg2 b62) b42

theorem d12700 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b40 : v 40 := u4x3 h.g42.c7569 (neg2 b70) b47 b33
  have b85 : v 85 := u4x0 (d12699 v h) b33 b6 b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b56 : v 56 := u5x2 h.g21.c3819 (neg2 b85) b36 b63 b42
  have b55 : ¬ v 55 := u5x2 h.g21.c3828 (neg2 b85) b36 b63 b42
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g40.c7311 (neg2 b61) b33 (neg2 b75) b47
  have b62 : ¬ v 62 := u9x7 (d9376 v h) (neg2 b77) b34 (neg2 b75) b33 (neg2 b56) (neg2 b40) (neg2 b76) b42
  have b64 : ¬ v 64 := u4x3 h.g7.c854 (neg2 b83) b6 b55
  have b68 : ¬ v 68 := u4x3 h.g17.c3302 (neg2 b83) b34 b33
  have b28 : v 28 := u4x1 h.g14.c2820 (neg2 b84) b55 b62
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b27 : ¬ v 27 := u4x0 h.g3.c378 (neg2 b48) (neg2 b28) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d12701 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b33 : v 33 := u3x0 (d12700 v h) b6 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b64 : ¬ v 64 := u4x0 (d11672 v h) b6 b5 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b57 : v 57 := u4x2 h.g23.c4024 b43 b47 b64
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b62 : v 62 := u6x1 (d10326 v h) b47 b71 b43 b5 (neg2 b70)
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  exact u5x5 h.g43.c7688 (neg2 b50) b6 (neg2 b76) b82 (neg2 b90)

theorem d12702 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x0 (d12701 v h) (neg2 b7) b36
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b33 : v 33 := u3x0 (d12700 v h) b6 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b62 : v 62 := u6x1 (d10326 v h) b47 b71 b43 b5 (neg2 b70)
  have b40 : v 40 := u4x2 h.g38.c7090 b5 b71 b85
  have b46 : ¬ v 46 := u6x0 (d12679 v h) b85 (neg2 b41) (neg2 b7) b71 b36
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b32 : ¬ v 32 := u7x0 (d10647 v h) (neg2 b33) (neg2 b35) (neg2 b7) b71 b85 (neg2 b40)
  exact u4x4 h.g36.c6645 (neg2 b54) b32 b82 b46

theorem d12703 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b33 : v 33 := u3x0 (d12700 v h) b6 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x0 (d12701 v h) (neg2 b7) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b69 : v 69 := u4x0 (d11665 v h) (neg2 b78) b5 b6
  have b43 : v 43 := u3x0 (d12702 v h) (neg2 b7) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b91 : v 91 := u4x3 h.g31.c5110 (neg2 b69) b36 b29
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3534 b36 (neg2 b62) b42
  have b76 : v 76 := u4x2 h.g48.c8495 (neg2 b62) b42 (neg2 b91)
  have b68 : ¬ v 68 := u5x4 h.g16.c3149 (neg2 b78) b29 b55 b34
  exact u4x4 h.g5.c682 (neg2 b76) b6 b5 b68

theorem d12704 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b33 : v 33 := u3x0 (d12700 v h) b6 b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b85 : ¬ v 85 := u3x0 (d12701 v h) (neg2 b7) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b64 : ¬ v 64 := u4x1 (d11677 v h) (neg2 b78) b5 b6
  have b43 : v 43 := u3x0 (d12702 v h) (neg2 b7) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b62 : ¬ v 62 := u3x0 (d12703 v h) (neg2 b7) b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b90 : ¬ v 90 := u5x4 h.g43.c7697 (neg2 b50) b6 b34 b82
  have b61 : ¬ v 61 := u4x0 h.g29.c4894 b29 b36 b90
  have b57 : ¬ v 57 := u4x0 (d11625 v h) b90 b29 b36
  have b71 : ¬ v 71 := u6x1 (d10495 v h) b90 b42 b36 b29 b5
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b46 : ¬ v 46 := u6x0 (d12679 v h) b85 (neg2 b41) (neg2 b7) b71 b36
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b76 : ¬ v 76 := u7x2 (d9679 v h) b6 b55 b62 b85 b29 b5
  have b28 : v 28 := u4x1 h.g14.c2820 (neg2 b84) b55 b62
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b22 : v 22 := u5x1 h.g29.c4843 (neg2 b60) b76 b83 b90
  exact u4x4 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b28) (neg2 b49)

theorem d12705 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b7 : ¬ v 7 := u2x0 (d12704 v h) b36
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b71 : v 71 := u4x1 h.g45.c8062 b7 b42 b85
  have b77 : ¬ v 77 := u4x1 h.g46.c8071 b7 b42 b85
  have b90 : v 90 := u6x0 (d10856 v h) (neg2 b71) b7 b29 b36 b42
  have b84 : v 84 := u4x3 h.g41.c7545 (neg2 b70) b47 b77
  have b82 : ¬ v 82 := u4x3 h.g41.c7548 (neg2 b70) b47 b77
  have b54 : ¬ v 54 := u4x0 h.g43.c7805 b34 b82 (neg2 b90)
  have b57 : ¬ v 57 := u4x0 (d11627 v h) (neg2 b71) b54 b7
  have b62 : ¬ v 62 := u5x3 h.g20.c3633 (neg2 b71) b36 b54 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  exact u4x4 h.g7.c876 (neg2 b84) b7 b55 b62

theorem d12706 (v : Nat → Prop) (h : Inputs v) : v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected z
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b48 : v 48 := u2x0 (d12632 v h) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : v 49 := u2x0 (d12670 v h) b36
  have b35 : v 35 := u2x0 (d12691 v h) b36
  have b34 : ¬ v 34 := u4x0 h.g4.c420 (neg2 b48) (neg2 b35) (neg2 b49)
  have b47 : ¬ v 47 := u2x0 (d12697 v h) b36
  have b7 : ¬ v 7 := u2x0 (d12704 v h) b36
  have b29 : v 29 := u2x0 (d12705 v h) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d10664 v h) b43 b42 b36
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b85 : v 85 := u4x3 h.g45.c8062 b7 b71 b42
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3819 (neg2 b85) b36 b63 b42
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  have b90 : v 90 := u5x4 h.g48.c8368 (neg2 b57) b7 (neg2 b77) b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b82 : ¬ v 82 := u5x0 h.g26.c4421 b47 (neg2 b56) b62 (neg2 b70)
  exact u5x5 h.g43.c7796 (neg2 b54) b34 (neg2 b76) b82 (neg2 b90)

theorem d12707 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 47 ∨ ¬ v 85 ∨ v 84 ∨ v 34 ∨ v 62 ∨ v 42 ∨ ¬ v 29 ∨ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b48 : v 48 := u4x1 h.g45.c8049 (neg2 b70) b34 b84
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b40 : ¬ v 40 := u4x3 h.g3.c382 (neg2 b29) (neg2 b36) (neg2 b33)
  have b41 : v 41 := u4x3 h.g21.c3816 (neg2 b77) b42 b40
  have b43 : ¬ v 43 := u4x1 h.g4.c425 (neg2 b36) (neg2 b41) (neg2 b48)
  have b63 : ¬ v 63 := u4x2 h.g23.c4028 b43 b47 (neg2 b70)
  have b56 : ¬ v 56 := u5x0 h.g28.c4736 b43 b75 b82 (neg2 b85)
  exact u4x4 (d11549 v h) b56 b63 (neg2 b85) b7

theorem d12708 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 77 ∨ v 76 ∨ ¬ v 6 ∨ v 70 ∨ v 47 ∨ ¬ v 85 ∨ v 78 ∨ v 34 ∨ v 42 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b63 : v 63 := u4x0 (d11556 v h) b56 (neg2 b85) b70
  have b41 : v 41 := u4x3 h.g21.c3798 (neg2 b77) b42 b54
  have b40 : v 40 := u4x3 h.g40.c7362 (neg2 b63) b47 b76
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u6x6 (d11352 v h) b78 (neg2 b29) b5 b47 (neg2 b85) (neg2 b40)

theorem d12709 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 21 ∨ ¬ v 33 ∨ v 63 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 70 ∨ ¬ v 85 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : ¬ v 50 := u4x1 (d11552 v h) b63 (neg2 b85) b70
  have b19 : ¬ v 19 := u7x0 (d11220 v h) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  exact u5x5 h.g11.c2215 (neg2 b85) b15 b19 b63 b70

theorem d12710 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 90 ∨ ¬ v 41 ∨ v 63 ∨ v 70 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b36 : v 36 := u1x0 (d12706 v h) 
  have b15 : v 15 := u5x1 h.g11.c2215 (neg2 b85) b19 b63 b70
  have b20 : v 20 := u5x1 h.g12.c2350 (neg2 b90) b19 b63 b70
  exact u4x4 h.g2.c278 (neg2 b15) (neg2 b36) (neg2 b20) (neg2 b41)

end Cached8101.SevenCore
