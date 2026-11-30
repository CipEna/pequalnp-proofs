import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup17

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14001 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 70 ∨ v 62 ∨ v 6 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  have b75 : v 75 := u5x2 h.g43.c7686 (neg2 b50) b6 b41 b48
  have b85 : ¬ v 85 := u4x2 (d11662 v h) (neg2 b50) b6 b70
  have b82 : v 82 := u4x1 (d11698 v h) (neg2 b50) (neg2 b71) b43
  have b33 : v 33 := u4x1 h.g17.c3269 (neg2 b82) b62 (neg2 b68)
  have b5 : v 5 := u4x0 h.g38.c7096 (neg2 b75) (neg2 b82) b85
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d14002 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 42 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b77 : ¬ v 77 := u6x0 (d14000 v h) b6 b42 b48 b49 b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b43 : v 43 := u7x0 (d14001 v h) b70 b62 b6 b48 b49 b41
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b38 : v 38 := u4x0 h.g20.c3600 b40 b41 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  have b52 : v 52 := u4x1 h.g23.c4068 b45 b48 b49
  have b21 : v 21 := u5x1 h.g47.c8224 (neg2 b52) b75 b42 b89
  have b20 : v 20 := u5x1 h.g43.c7740 (neg2 b52) b75 b41 b48
  exact u4x4 h.g2.c273 (neg2 b20) (neg2 b34) (neg2 b21) (neg2 b35)

theorem d14003 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b69 : ¬ v 69 := u4x0 (d13999 v h) b48 b49 b41
  have b34 : ¬ v 34 := u5x0 (d14002 v h) b42 b48 b49 b41
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b6 : v 6 := u4x0 h.g42.c7596 b34 b41 b48
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8055 b48 b34 b41
  have b20 : v 20 := u4x0 h.g42.c7650 b34 b41 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b62 : ¬ v 62 := u7x5 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b74 : v 74 := u4x1 h.g46.c8145 b28 b42 b49
  have b73 : v 73 := u4x1 h.g46.c8118 b21 b42 b49
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b4 : v 4 := u4x0 h.g34.c6445 (neg2 b74) b78 b85
  have b39 : v 39 := u5x1 h.g20.c3715 (neg2 b74) b54 b41 b68
  have b38 : v 38 := u5x1 h.g20.c3688 (neg2 b73) b54 b41 b68
  have b3 : v 3 := u4x0 h.g33.c5797 (neg2 b73) b78 b85
  exact u4x4 h.g0.c96 (neg2 b3) (neg2 b38) (neg2 b4) (neg2 b39)

theorem d14004 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 62 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : v 42 := u4x0 (d14003 v h) b48 b49 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b69 : ¬ v 69 := u4x0 (d13999 v h) b48 b49 b41
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b27 : v 27 := u4x0 h.g43.c7677 b34 b41 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b83 : ¬ v 83 := u4x0 h.g17.c3283 b34 b55 b69
  have b85 : ¬ v 85 := u5x0 h.g17.c3337 b29 b56 b34 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b84 : ¬ v 84 := u5x0 h.g26.c4471 b49 b55 b48 b69
  have b57 : ¬ v 57 := u4x0 (d11637 v h) b76 b83 b90
  have b63 : ¬ v 63 := u4x0 h.g49.c8517 b49 b76 b83
  have b61 : ¬ v 61 := u5x0 h.g29.c4870 b29 b76 b83 b90
  have b91 : ¬ v 91 := u4x0 h.g15.c3009 b28 b56 b63
  have b64 : ¬ v 64 := u4x1 (d11605 v h) b91 b77 b84
  have b33 : v 33 := u4x1 h.g15.c3052 b29 b57 b64
  have b71 : ¬ v 71 := u4x0 (d11612 v h) b68 b61 b54
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d14005 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 27 ∨ ¬ v 67 ∨ ¬ v 68 ∨ v 40 ∨ ¬ v 34 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u4x1 h.g41.c7513 (neg2 b68) b40 b91
  have b26 : v 26 := u5x1 h.g41.c7468 (neg2 b67) b77 b40 b91
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27) (neg2 b34)

theorem d14006 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 63 ∨ v 54 ∨ v 62 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b6 : ¬ v 6 := u5x0 (d14004 v h) b62 b48 b49 b41
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b42 : v 42 := u4x0 (d14003 v h) b48 b49 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b43 : v 43 := u7x0 (d14001 v h) b70 b62 b6 b48 b49 b41
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b34 : v 34 := u4x1 h.g42.c7596 b6 b41 b48
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b27 : v 27 := u5x1 h.g44.c7956 (neg2 b67) b77 b41 b48
  have b28 : ¬ v 28 := u4x2 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b35)
  have b91 : v 91 := u7x0 (d14005 v h) (neg2 b27) (neg2 b67) (neg2 b68) b40 (neg2 b34) b77
  have b56 : v 56 := u4x2 h.g15.c3009 (neg2 b91) b28 b63
  have b26 : v 26 := u5x2 h.g15.c3025 (neg2 b91) b28 b63 b70
  have b83 : ¬ v 83 := u4x0 h.g26.c4455 b48 (neg2 b56) b49
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b61 : ¬ v 61 := u5x0 h.g29.c4870 b29 b76 b83 b90
  exact u5x5 h.g12.c2468 (neg2 b71) b22 b54 b61 (neg2 b67)

theorem d14007 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 78 ∨ ¬ v 43 ∨ ¬ v 42 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d14008 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 62 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b42 : v 42 := u4x0 (d14003 v h) b48 b49 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b6 : ¬ v 6 := u5x0 (d14004 v h) b62 b48 b49 b41
  have b43 : v 43 := u7x0 (d14001 v h) b70 b62 b6 b48 b49 b41
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b64 : ¬ v 64 := u5x0 h.g44.c7875 b6 b77 b41 b48
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b34 : v 34 := u4x1 h.g42.c7596 b6 b41 b48
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b69 : ¬ v 69 := u4x0 (d13999 v h) b48 b49 b41
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b78 : ¬ v 78 := u5x0 (d10419 v h) (neg2 b68) b90 b89 b29
  have b39 : ¬ v 39 := u5x0 (d14007 v h) b78 (neg2 b43) (neg2 b42) (neg2 b35)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b27 : v 27 := u5x1 h.g44.c7956 (neg2 b67) b77 b41 b48
  have b63 : v 63 := u7x1 (d14006 v h) (neg2 b67) b54 b62 b48 b49 b41
  have b28 : ¬ v 28 := u4x2 h.g3.c336 (neg2 b27) (neg2 b34) (neg2 b35)
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b55 : v 55 := u5x2 h.g26.c4438 (neg2 b83) b48 b62 b69
  have b5 : v 5 := u5x2 h.g7.c865 (neg2 b83) b6 b62 b69
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b75 : v 75 := u4x2 h.g44.c7821 (neg2 b55) b41 b48
  have b13 : v 13 := u9x0 (d12919 v h) (neg2 b83) (neg2 b63) (neg2 b55) b41 b54 b49 (neg2 b43) b48
  have b14 : ¬ v 14 := u6x0 (d13916 v h) b64 (neg2 b35) (neg2 b5) (neg2 b34) (neg2 b42)
  have b61 : ¬ v 61 := u4x2 h.g15.c3038 b29 b50 (neg2 b68)
  have b26 : v 26 := u4x1 h.g13.c2595 (neg2 b75) b61 b28
  have b12 : ¬ v 12 := u4x0 h.g1.c166 (neg2 b26) (neg2 b13) (neg2 b27)
  exact u4x4 h.g9.c1299 (neg2 b75) b12 b61 b14

theorem d14009 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : v 42 := u4x0 (d14003 v h) b48 b49 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b69 : ¬ v 69 := u4x0 (d13999 v h) b48 b49 b41
  have b6 : ¬ v 6 := u5x0 (d14004 v h) b62 b48 b49 b41
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b64 : ¬ v 64 := u5x0 h.g44.c7875 b6 b77 b41 b48
  have b43 : v 43 := u7x0 (d14001 v h) b70 b62 b6 b48 b49 b41
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b54 : v 54 := u5x0 (d14008 v h) b62 b48 b49 b41
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b82 : v 82 := u5x3 h.g28.c4690 (neg2 b54) b29 (neg2 b71) b89
  have b5 : v 5 := u4x1 h.g6.c841 (neg2 b82) (neg2 b57) b69
  have b33 : v 33 := u5x1 h.g17.c3259 (neg2 b82) (neg2 b54) b62 b69
  exact u4x4 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7) (neg2 b35)

theorem d14010 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b62 : v 62 := u4x0 (d14009 v h) b48 b49 b41
  have b42 : v 42 := u4x0 (d14003 v h) b48 b49 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b76 : v 76 := u4x2 h.g40.c7333 (neg2 b62) b40 b90
  have b75 : ¬ v 75 := u4x2 h.g40.c7342 (neg2 b62) b40 b90
  have b6 : v 6 := u4x0 h.g42.c7587 (neg2 b76) b41 b48
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b34 : v 34 := u5x1 h.g43.c7792 (neg2 b54) b75 b41 b89
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d14011 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : v 35 := u4x0 (d13998 v h) b48 b41 b49
  have b69 : ¬ v 69 := u4x0 (d13999 v h) b48 b49 b41
  have b42 : v 42 := u4x0 (d14003 v h) b48 b49 b41
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b40 : v 40 := u4x0 (d14010 v h) b48 b49 b41
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b34 : v 34 := u4x2 h.g17.c3274 (neg2 b82) b33 b69
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d14013 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 78 ∨ ¬ v 84 ∨ v 29 ∨ v 5 ∨ v 34 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b55 : v 55 := u9x3 (d11496 v h) (neg2 b84) b5 b29 b42 b49 b41 b34 (neg2 b70)
  have b75 : v 75 := u5x2 h.g47.c8304 (neg2 b55) b42 (neg2 b84) b49
  have b89 : v 89 := u4x3 h.g44.c7837 (neg2 b55) b41 b34
  exact u4x4 h.g38.c7094 b5 (neg2 b75) b78 (neg2 b89)

theorem d14014 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 5 ∨ ¬ v 35 ∨ ¬ v 40 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b42 : v 42 := u8x0 (d14013 v h) b78 (neg2 b84) b29 b5 b34 b49 b41
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b85 : ¬ v 85 := u9x5 (d13479 v h) b5 b43 (neg2 b42) b41 b33 b49 b34 (neg2 b70)
  exact u4x4 h.g38.c7102 b5 b33 b78 b85

theorem d14015 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 42 ∨ ¬ v 40 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d14016 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 35 ∨ ¬ v 40 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u6x0 (d14014 v h) b5 (neg2 b35) (neg2 b40) b49 b41
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b42 : ¬ v 42 := u3x1 (d13256 v h) (neg2 b35) (neg2 b29)
  have b89 : v 89 := u5x0 (d14015 v h) b42 (neg2 b40) b49 b41
  have b78 : v 78 := u4x2 h.g38.c7103 b5 b33 (neg2 b89)
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b55 : ¬ v 55 := u4x2 h.g21.c3807 (neg2 b77) b42 b41
  have b62 : ¬ v 62 := u4x0 h.g48.c8505 b42 (neg2 b77) b49
  exact u5x5 h.g25.c4305 (neg2 b78) b43 b55 b62 b49

theorem d14017 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 55 ∨ v 42 ∨ v 43 ∨ ¬ v 70 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b62 : v 62 := u5x3 h.g25.c4305 (neg2 b78) b43 b55 b49
  exact u4x4 h.g48.c8505 (neg2 b62) b42 (neg2 b77) b49

theorem d14018 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 75 ∨ v 71 ∨ v 63 ∨ ¬ v 54 ∨ v 77 ∨ ¬ v 62 ∨ v 78 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b56 : v 56 := u5x2 h.g22.c3980 (neg2 b91) b42 b63 (neg2 b69)
  have b4 : ¬ v 4 := u7x0 (d10949 v h) (neg2 b47) (neg2 b40) (neg2 b35) (neg2 b56) (neg2 b7) (neg2 b5)
  have b88 : ¬ v 88 := u4x3 h.g34.c6437 b4 b71 b78
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  have b26 : ¬ v 26 := u4x0 h.g3.c376 (neg2 b47) (neg2 b27) (neg2 b48)
  have b32 : v 32 := u4x2 h.g37.c6865 (neg2 b62) b39 b90
  have b82 : ¬ v 82 := u4x2 h.g39.c7177 b26 (neg2 b75) b88
  have b30 : v 30 := u7x0 (d11488 v h) b82 b90 (neg2 b54) (neg2 b62) (neg2 b47) (neg2 b40)
  have b37 : ¬ v 37 := u3x1 (d13249 v h) (neg2 b30) (neg2 b29)
  have b44 : ¬ v 44 := u4x1 h.g3.c407 (neg2 b30) (neg2 b32) (neg2 b46)
  exact u4x4 h.g32.c5742 (neg2 b69) b37 b77 b44

theorem d14019 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 71 ∨ ¬ v 57 ∨ v 63 ∨ ¬ v 54 ∨ v 77 ∨ ¬ v 62 ∨ v 78 ∨ ¬ v 29 ∨ v 68 ∨ ¬ v 5 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b69 : ¬ v 69 := u14x0 (d14018 v h) (neg2 b75) b71 b63 (neg2 b54) b77 (neg2 b62) b78 (neg2 b29) (neg2 b5) (neg2 b35) (neg2 b40) (neg2 b48) b41
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b61 : ¬ v 61 := u5x0 h.g40.c7309 b33 (neg2 b75) b83 b90
  have b4 : ¬ v 4 := u7x0 (d13733 v h) b90 (neg2 b62) (neg2 b5) b83 (neg2 b35) (neg2 b40)
  have b74 : ¬ v 74 := u5x2 h.g36.c6715 (neg2 b57) b4 b83 b90
  have b26 : v 26 := u4x1 h.g13.c2593 (neg2 b75) b61 b68
  have b88 : ¬ v 88 := u4x3 h.g34.c6437 b4 b71 b78
  have b28 : v 28 := u4x0 h.g46.c8143 b74 b42 b88
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d14020 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 35 ∨ ¬ v 40 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : v 5 := u5x0 (d14016 v h) (neg2 b35) (neg2 b40) b49 b41
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u10x0 (d11406 v h) b42 (neg2 b85) b43 b33 (neg2 b47) b6 b49 (neg2 b40) (neg2 b48)
  have b55 : ¬ v 55 := u10x0 (d11411 v h) (neg2 b29) b42 (neg2 b85) b43 b41 (neg2 b47) b49 (neg2 b40) (neg2 b70)
  have b78 : ¬ v 78 := u6x0 (d14017 v h) b55 b42 b43 (neg2 b70) b49
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b89 : v 89 := u5x0 (d14015 v h) b42 (neg2 b40) b49 b41
  have b68 : ¬ v 68 := u4x3 h.g18.c3464 (neg2 b89) b33 b34
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b76 : v 76 := u4x2 h.g48.c8496 (neg2 b62) b42 b49
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b54 : v 54 := u5x2 h.g21.c3766 (neg2 b76) b41 (neg2 b62) b68
  have b50 : ¬ v 50 := u4x2 h.g5.c673 (neg2 b76) b6 b68
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b71 : ¬ v 71 := u12x0 (d11409 v h) (neg2 b57) b90 b55 b77 b42 (neg2 b85) b43 b33 b41 b6 (neg2 b70)
  have b75 : ¬ v 75 := u15x0 (d14019 v h) b71 (neg2 b57) b63 (neg2 b54) b77 (neg2 b62) b78 (neg2 b29) b68 (neg2 b5) (neg2 b35) (neg2 b40) (neg2 b48) b41
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b69 : ¬ v 69 := u4x0 h.g45.c8008 b41 b77 b91
  have b12 : ¬ v 12 := u6x1 (d13423 v h) b64 (neg2 b47) b50 (neg2 b40) (neg2 b48)
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b79 : v 79 := u4x2 h.g38.c7130 b12 b33 (neg2 b89)
  have b4 : ¬ v 4 := u7x0 (d13733 v h) b90 (neg2 b62) (neg2 b5) b83 (neg2 b35) (neg2 b40)
  have b30 : v 30 := u7x0 (d11488 v h) b82 b90 (neg2 b54) (neg2 b62) (neg2 b47) (neg2 b40)
  have b44 : v 44 := u5x1 h.g32.c5764 (neg2 b70) b77 (neg2 b79) b91
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b32 : v 32 := u5x2 h.g36.c6724 (neg2 b57) b4 b83 b90
  exact u4x4 h.g3.c407 (neg2 b30) (neg2 b44) (neg2 b32) (neg2 b46)

theorem d14021 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : v 5 := u5x0 (d14016 v h) (neg2 b35) (neg2 b40) b49 b41
  have b42 : ¬ v 42 := u4x3 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b85 : v 85 := u9x0 (d11404 v h) b43 b33 b41 b6 (neg2 b7) b49 (neg2 b40) (neg2 b70)
  have b29 : v 29 := u10x0 (d11406 v h) b42 (neg2 b85) b43 b33 (neg2 b47) b6 b49 (neg2 b40) (neg2 b48)
  have b55 : ¬ v 55 := u10x0 (d11411 v h) (neg2 b29) b42 (neg2 b85) b43 b41 (neg2 b47) b49 (neg2 b40) (neg2 b70)
  have b62 : ¬ v 62 := u5x0 (d14020 v h) (neg2 b35) (neg2 b40) b49 b41
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b28 : v 28 := u4x0 h.g46.c8154 (neg2 b77) b42 b49
  have b14 : v 14 := u4x0 h.g46.c8100 (neg2 b77) b42 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8343 b49 (neg2 b77) b42
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  have b8 : ¬ v 8 := u4x0 h.g1.c174 (neg2 b29) (neg2 b14) (neg2 b35)
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b27 : v 27 := u4x2 h.g12.c2410 b22 b26 b64
  have b13 : v 13 := u4x2 h.g8.c1114 b8 b12 b64
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d14022 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b35 : ¬ v 35 := u4x0 (d14021 v h) (neg2 b40) b49 b41
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b33 : v 33 := u6x2 (d11753 v h) b35 b49 b43 b34 (neg2 b70)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b85 : ¬ v 85 := u6x3 (d11351 v h) b29 b43 b49 b35 (neg2 b70)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  exact u6x6 (d11360 v h) (neg2 b71) b54 b49 b43 b35 (neg2 b70)

theorem d14023 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 34 ∨ ¬ v 71 ∨ v 29 ∨ v 43 ∨ ¬ v 70 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  exact u6x6 (d11360 v h) (neg2 b71) b54 b49 b43 b35 (neg2 b70)

theorem d14024 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 5 ∨ v 77 ∨ ¬ v 42 ∨ v 29 ∨ v 43 ∨ ¬ v 48 ∨ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b35 : v 35 := u7x0 (d14023 v h) b34 (neg2 b71) b29 b43 (neg2 b70) b49
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d14025 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 34 ∨ v 5 ∨ v 29 ∨ v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b85 : v 85 := u8x0 (d14024 v h) b5 b77 (neg2 b42) b29 b43 (neg2 b48) b49
  have b35 : v 35 := u5x4 (d11347 v h) (neg2 b84) b29 b49 (neg2 b85)
  have b63 : ¬ v 63 := u8x5 (d10553 v h) (neg2 b71) b40 b43 b34 b77 (neg2 b85) b49
  have b64 : ¬ v 64 := u4x0 (d11553 v h) b63 b5 (neg2 b85)
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b82 : v 82 := u4x1 (d11698 v h) (neg2 b50) (neg2 b71) b43
  have b69 : v 69 := u6x1 (d13957 v h) (neg2 b48) b40 b54 (neg2 b42) b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b61 : v 61 := u5x3 h.g24.c4116 (neg2 b71) b43 b54 b49
  have b89 : ¬ v 89 := u5x4 h.g41.c7520 (neg2 b69) b40 b77 (neg2 b82)
  have b83 : v 83 := u5x3 h.g29.c4872 (neg2 b61) b29 b76 b43
  exact u10x10 (d13826 v h) (neg2 b83) (neg2 b35) b89 (neg2 b61) (neg2 b70) b40 b49 b34 (neg2 b42) b41

theorem d14026 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 5 ∨ v 29 ∨ v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b71 : ¬ v 71 := u7x0 (d14025 v h) b34 b5 b29 b43 b49 b41
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b55 : ¬ v 55 := u4x0 h.g44.c7837 b41 b34 b89
  have b69 : v 69 := u6x1 (d13957 v h) (neg2 b48) b40 b54 (neg2 b42) b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3770 b41 b54 (neg2 b69)
  have b62 : v 62 := u4x3 h.g26.c4467 (neg2 b84) b49 b55
  have b90 : ¬ v 90 := u4x3 h.g45.c8027 (neg2 b69) b41 b34
  exact u4x4 h.g40.c7333 (neg2 b62) b40 b76 b90

theorem d14027 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 29 ∨ v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b85 : v 85 := u8x0 (d14024 v h) b5 b77 (neg2 b42) b29 b43 (neg2 b48) b49
  have b35 : v 35 := u5x4 (d11347 v h) (neg2 b84) b29 b49 (neg2 b85)
  have b34 : v 34 := u6x0 (d14026 v h) b5 b29 b43 b49 b41
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b76 : ¬ v 76 := u8x0 (d11415 v h) b89 b29 b5 (neg2 b85) b43 b33 b6
  have b64 : ¬ v 64 := u4x0 (d11672 v h) b6 b5 (neg2 b85)
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b68 : ¬ v 68 := u5x4 h.g18.c3350 (neg2 b85) b29 b33 b63
  have b90 : v 90 := u5x4 h.g39.c7198 (neg2 b57) b5 b76 b40
  have b71 : ¬ v 71 := u4x0 (d11668 v h) b68 b6 b5
  exact u4x4 h.g42.c7577 b6 b71 b41 (neg2 b90)

theorem d14028 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 33 ∨ v 6 ∨ v 78 ∨ ¬ v 84 ∨ v 29 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b85 : v 85 := u4x3 h.g42.c7570 b6 b71 b78
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  have b76 : ¬ v 76 := u4x2 h.g44.c7828 (neg2 b55) b41 b89
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  exact u5x5 h.g18.c3350 (neg2 b85) b29 b33 b63 (neg2 b68)

theorem d14029 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 82 ∨ ¬ v 54 ∨ v 33 ∨ ¬ v 84 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b68 : ¬ v 68 := u5x4 h.g17.c3260 (neg2 b82) b33 (neg2 b54) b62
  have b75 : v 75 := u4x2 h.g44.c7819 (neg2 b55) b41 b89
  exact u5x5 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41 b68

theorem d14030 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 29 ∨ v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b5 : v 5 := u5x0 (d14027 v h) b29 b43 b49 b41
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b71 : v 71 := u8x0 (d14028 v h) b33 b6 b78 (neg2 b84) b29 b49 b41
  have b57 : v 57 := u7x0 (d10897 v h) (neg2 b71) b33 b29 b6 b43 b49
  have b54 : v 54 := u7x0 (d10898 v h) (neg2 b71) b33 b29 b6 b43 b49
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b35 : v 35 := u4x1 h.g47.c8295 (neg2 b54) (neg2 b84) b49
  have b82 : v 82 := u4x2 h.g28.c4701 (neg2 b54) b29 b43
  have b62 : v 62 := u7x0 (d14029 v h) (neg2 b82) (neg2 b54) b33 (neg2 b84) b49 b41
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b69 : ¬ v 69 := u5x0 h.g45.c8006 b41 b77 (neg2 b83) (neg2 b90)
  have b76 : ¬ v 76 := u4x1 h.g42.c7586 b6 b41 (neg2 b90)
  have b64 : ¬ v 64 := u5x0 h.g44.c7874 b6 b77 b41 (neg2 b90)
  have b55 : v 55 := u4x2 h.g7.c853 (neg2 b83) b6 b69
  have b61 : ¬ v 61 := u6x4 (d13186 v h) b33 b69 (neg2 b54) b40 b29
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b75 : v 75 := u4x2 h.g44.c7820 (neg2 b55) b41 (neg2 b90)
  have b68 : v 68 := u5x4 h.g21.c3751 (neg2 b75) b40 (neg2 b55) b41
  have b56 : ¬ v 56 := u5x2 h.g24.c4124 (neg2 b71) b43 b61 (neg2 b70)
  have b91 : v 91 := u5x4 h.g41.c7501 (neg2 b68) b33 (neg2 b75) (neg2 b82)
  have b34 : v 34 := u4x1 h.g43.c7810 (neg2 b54) b41 b89
  have b14 : ¬ v 14 := u6x0 (d13916 v h) b64 (neg2 b35) (neg2 b5) (neg2 b34) (neg2 b42)
  exact u4x4 h.g10.c1713 (neg2 b91) b14 b56 b63

theorem d14031 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b5 : v 5 := u5x0 (d14027 v h) b29 b43 b49 b41
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b33 : v 33 := u5x0 (d14030 v h) b29 b43 b49 b41
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b85 : ¬ v 85 := u6x3 (d11351 v h) b29 b43 b49 b35 (neg2 b70)
  exact u4x4 h.g42.c7588 b6 b34 b78 b85

theorem d14034 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u4x0 h.g21.c3816 b42 b40 b41
  have b84 : ¬ v 84 := u5x2 (d10337 v h) b41 b49 b40 b42
  exact u4x4 h.g31.c5115 (neg2 b70) b43 b77 b84

theorem d14036 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : v 29 := u4x0 (d14031 v h) b43 b49 b41
  have b42 : v 42 := u4x0 (d14034 v h) b43 b49 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b69 : v 69 := u6x1 (d13957 v h) (neg2 b48) b40 b54 (neg2 b42) b41
  exact u4x4 h.g41.c7522 (neg2 b69) b40 b77 b91

theorem d14037 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ v 35 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b69 : v 69 := u6x1 (d13957 v h) (neg2 b48) b40 b54 (neg2 b42) b41
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  exact u4x4 h.g45.c8008 (neg2 b69) b41 b77 b91

theorem d14038 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u3x0 (d14036 v h) b49 b41
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : ¬ v 84 := u4x0 (d14037 v h) b35 b49 b41
  have b42 : v 42 := u6x5 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) (neg2 b47) b84
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b22 : ¬ v 22 := u5x0 (d13954 v h) (neg2 b46) (neg2 b43) (neg2 b48) (neg2 b42)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b54 : v 54 := u6x3 (d13957 v h) (neg2 b48) b69 b40 (neg2 b42) b41
  have b85 : ¬ v 85 := u5x4 h.g30.c5033 (neg2 b67) b22 b77 b84
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b5 : ¬ v 5 := u6x3 (d13933 v h) b84 (neg2 b43) b85 (neg2 b70) b77
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b6 : ¬ v 6 := u6x2 (d13945 v h) (neg2 b46) (neg2 b33) b85 (neg2 b43) (neg2 b48)
  exact u4x4 h.g6.c844 (neg2 b82) b5 b6 b69

theorem d14039 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u3x0 (d14036 v h) b49 b41
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u6x5 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) (neg2 b47) b84
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b46 : v 46 := u4x1 h.g38.c7059 (neg2 b70) b77 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b22 : ¬ v 22 := u5x0 (d13954 v h) (neg2 b46) (neg2 b43) (neg2 b48) (neg2 b42)
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b85 : ¬ v 85 := u5x4 h.g30.c5033 (neg2 b67) b22 b77 b84
  have b5 : ¬ v 5 := u6x3 (d13933 v h) b84 (neg2 b43) b85 (neg2 b70) b77
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b6 : ¬ v 6 := u6x2 (d13945 v h) (neg2 b46) (neg2 b33) b85 (neg2 b43) (neg2 b48)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  exact u4x4 h.g42.c7594 b6 b34 b41 b85

theorem d14040 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 33 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : v 35 := u3x0 (d14038 v h) b49 b41
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b84 : v 84 := u3x0 (d14039 v h) b49 b41
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b43 : v 43 := u3x0 (d14036 v h) b49 b41
  have b22 : ¬ v 22 := u5x0 (d13950 v h) (neg2 b84) (neg2 b43) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b56 : ¬ v 56 := u8x1 (d13935 v h) b85 b34 b49 (neg2 b48) b40 b77 b41
  have b46 : ¬ v 46 := u6x0 (d13945 v h) (neg2 b33) (neg2 b6) b85 (neg2 b43) (neg2 b48)
  have b81 : ¬ v 81 := u4x3 h.g38.c7062 (neg2 b70) b46 b77
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b88 : v 88 := u4x3 h.g27.c4555 b22 (neg2 b71) b81
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b78 : v 78 := u6x2 (d10414 v h) (neg2 b39) b85 (neg2 b7) (neg2 b35) (neg2 b42)
  have b68 : ¬ v 68 := u5x4 h.g18.c3419 (neg2 b88) b32 b56 b34
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b61 : v 61 := u4x2 (d11617 v h) (neg2 b71) b68 b5
  have b83 : v 83 := u4x2 h.g36.c6833 (neg2 b61) b32 (neg2 b88)
  have b90 : v 90 := u5x4 h.g29.c4873 (neg2 b61) b29 b76 (neg2 b78)
  exact u4x4 (d10184 v h) (neg2 b83) (neg2 b90) b34 b41

theorem d14041 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : v 35 := u3x0 (d14038 v h) b49 b41
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b84 : v 84 := u3x0 (d14039 v h) b49 b41
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b43 : v 43 := u3x0 (d14036 v h) b49 b41
  have b22 : ¬ v 22 := u5x0 (d13950 v h) (neg2 b84) (neg2 b43) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b85 : v 85 := u4x0 (d14040 v h) (neg2 b33) b49 b41
  have b81 : v 81 := u4x2 h.g27.c4565 b22 b29 (neg2 b85)
  have b78 : ¬ v 78 := u4x2 h.g27.c4568 b22 b29 (neg2 b85)
  have b46 : v 46 := u4x1 h.g38.c7062 (neg2 b70) b77 (neg2 b81)
  have b39 : ¬ v 39 := u5x0 (d14007 v h) b78 (neg2 b43) (neg2 b42) (neg2 b35)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b54 : ¬ v 54 := u5x2 h.g16.c3238 (neg2 b81) b32 b34 b69
  exact u6x6 (d13957 v h) (neg2 b48) b69 b40 b54 (neg2 b42) b41

theorem d14042 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b84 : v 84 := u3x0 (d14039 v h) b49 b41
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b33 : ¬ v 33 := u3x0 (d14041 v h) b49 b41
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b35 : v 35 := u3x0 (d14038 v h) b49 b41
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b43 : v 43 := u3x0 (d14036 v h) b49 b41
  have b22 : ¬ v 22 := u5x0 (d13950 v h) (neg2 b84) (neg2 b43) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b81 : v 81 := u4x2 h.g27.c4565 b22 b29 (neg2 b85)
  have b78 : ¬ v 78 := u4x2 h.g27.c4568 b22 b29 (neg2 b85)
  have b46 : v 46 := u4x1 h.g38.c7062 (neg2 b70) b77 (neg2 b81)
  have b39 : ¬ v 39 := u5x0 (d14007 v h) b78 (neg2 b43) (neg2 b42) (neg2 b35)
  have b69 : ¬ v 69 := u4x3 h.g20.c3626 b39 b40 b41
  have b54 : v 54 := u6x3 (d13957 v h) (neg2 b48) b69 b40 (neg2 b42) b41
  have b34 : v 34 := u4x1 h.g43.c7810 (neg2 b54) b41 b89
  have b32 : v 32 := u4x1 h.g36.c6646 (neg2 b54) (neg2 b81) b89
  exact u4x4 h.g3.c416 (neg2 b32) (neg2 b46) (neg2 b34) (neg2 b48)

theorem d14043 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 85 ∨ ¬ v 43 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g3.c416 (neg2 b46) (neg2 b34) (neg2 b48)
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d14044 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u3x0 (d14011 v h) b49 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x0 (d14022 v h) b49 b41
  have b43 : v 43 := u3x0 (d14036 v h) b49 b41
  have b35 : v 35 := u3x0 (d14038 v h) b49 b41
  have b84 : v 84 := u3x0 (d14039 v h) b49 b41
  have b42 : v 42 := u5x4 (d10337 v h) b41 b49 (neg2 b84) b40
  have b22 : ¬ v 22 := u5x0 (d13950 v h) (neg2 b84) (neg2 b43) (neg2 b48) (neg2 b42)
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b33 : ¬ v 33 := u3x0 (d14041 v h) b49 b41
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b85 : ¬ v 85 := u3x0 (d14042 v h) b49 b41
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b6 : ¬ v 6 := u5x2 (d12058 v h) b33 b40 b85 (neg2 b48)
  have b34 : v 34 := u4x1 h.g42.c7594 b6 b41 b85
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b71 : v 71 := u4x1 h.g42.c7576 b6 b41 b85
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b46 : ¬ v 46 := u6x0 (d14043 v h) (neg2 b34) (neg2 b5) b85 (neg2 b43) (neg2 b48)
  have b81 : ¬ v 81 := u4x3 h.g38.c7062 (neg2 b70) b46 b77
  have b39 : v 39 := u4x3 h.g38.c7065 (neg2 b70) b46 b77
  have b88 : v 88 := u4x3 h.g27.c4555 b22 (neg2 b71) b81
  have b32 : ¬ v 32 := u4x0 h.g3.c396 (neg2 b39) (neg2 b35) (neg2 b42)
  have b78 : v 78 := u6x2 (d10414 v h) (neg2 b39) b85 (neg2 b7) (neg2 b35) (neg2 b42)
  have b68 : ¬ v 68 := u5x4 h.g18.c3431 (neg2 b88) b32 b33 b63
  have b54 : ¬ v 54 := u5x0 h.g28.c4693 b29 (neg2 b71) (neg2 b78) b89
  exact u4x4 (d11659 v h) (neg2 b71) b54 b68 b6

theorem d14045 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b89 : ¬ v 89 := u4x0 h.g22.c3951 b40 b41 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3978 b41 b40 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b62 : ¬ v 62 := u4x2 (d12812 v h) b41 b40 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b84 : v 84 := u6x4 (d12723 v h) (neg2 b43) (neg2 b48) (neg2 b70) (neg2 b47) b42
  have b55 : ¬ v 55 := u5x0 h.g47.c8302 b42 b75 (neg2 b84) b89
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b21 : v 21 := u4x1 h.g11.c2172 (neg2 b84) b55 b62
  have b57 : ¬ v 57 := u5x0 h.g39.c7198 b5 b76 b40 b90
  have b15 : v 15 := u4x0 h.g10.c1738 b50 b57 b64
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d14046 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 48 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : ¬ v 43 := u4x0 (d14045 v h) (neg2 b48) b40 b41
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b89 : ¬ v 89 := u4x0 h.g22.c3951 b40 b41 b42
  have b90 : ¬ v 90 := u4x0 h.g22.c3978 b41 b40 b42
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b50 : ¬ v 50 := u5x0 h.g43.c7684 b6 b75 b41 b89
  have b57 : ¬ v 57 := u5x0 h.g39.c7198 b5 b76 b40 b90
  exact u4x4 h.g22.c4007 b43 b50 b57 (neg2 b70)

theorem d14047 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b43 : ¬ v 43 := u4x0 (d14045 v h) (neg2 b48) b40 b41
  have b42 : v 42 := u4x0 (d14046 v h) (neg2 b48) b40 b41
  have b77 : ¬ v 77 := u3x0 (d13915 v h) (neg2 b42) b41
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b69 : ¬ v 69 := u7x0 (d10988 v h) b78 b41 b40 (neg2 b42) (neg2 b7) (neg2 b49)
  have b54 : v 54 := u6x3 (d13957 v h) (neg2 b48) b69 b40 (neg2 b42) b41
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b29 : v 29 := u4x1 h.g28.c4701 (neg2 b54) b82 b43
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b89 : v 89 := u4x3 h.g47.c8290 (neg2 b54) b35 b82
  have b34 : v 34 := u5x3 h.g17.c3319 (neg2 b84) b35 (neg2 b54) b69
  exact u7x7 (d13836 v h) (neg2 b89) b35 (neg2 b54) b40 b5 (neg2 b34) b41

theorem d14048 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 43 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u3x0 (d14047 v h) b40 b41
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b82 : v 82 := u4x1 (d11698 v h) (neg2 b50) (neg2 b71) b43
  have b75 : v 75 := u5x2 h.g43.c7686 (neg2 b50) b6 b41 b48
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  exact u4x4 h.g21.c3761 (neg2 b75) b40 b41 (neg2 b69)

theorem d14049 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u3x1 (d13915 v h) (neg2 b77) b41
  exact u4x4 h.g21.c3816 (neg2 b77) b42 b40 b41

theorem d14050 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : v 6 := u4x0 (d14048 v h) b43 b40 b41
  have b48 : ¬ v 48 := u3x0 (d14047 v h) b40 b41
  have b77 : ¬ v 77 := u3x0 (d14049 v h) b40 b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b62 : ¬ v 62 := u7x5 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b6)
  have b91 : ¬ v 91 := u4x0 h.g22.c4005 b42 b40 b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b64 : ¬ v 64 := u5x0 h.g40.c7387 b5 b77 b40 b91
  have b50 : ¬ v 50 := u4x1 (d11721 v h) b75 b43 b82
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d14051 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u3x0 (d14047 v h) b40 b41
  have b77 : ¬ v 77 := u3x0 (d14049 v h) b40 b41
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u4x0 (d14048 v h) b43 b40 b41
  have b42 : v 42 := u4x0 (d14050 v h) b43 b40 b41
  have b54 : v 54 := u6x3 (d13967 v h) (neg2 b49) b69 b40 (neg2 b42) b41
  have b34 : v 34 := u4x1 h.g43.c7812 (neg2 b54) b41 b48
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b84 : ¬ v 84 := u4x2 h.g47.c8293 (neg2 b54) b35 b89
  have b33 : v 33 := u5x0 (d13844 v h) b90 (neg2 b82) b35 b40
  exact u11x11 (d13965 v h) (neg2 b82) (neg2 b33) b84 (neg2 b34) b5 b43 b90 b48 b69 b40 b41

theorem d14052 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b48 : ¬ v 48 := u3x0 (d14047 v h) b40 b41
  have b77 : ¬ v 77 := u3x0 (d14049 v h) b40 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b43 : v 43 := u3x0 (d14051 v h) b40 b41
  have b42 : ¬ v 42 := u3x2 (d13242 v h) (neg2 b49) (neg2 b43)
  have b38 : v 38 := u4x0 h.g20.c3600 b40 b41 b42
  have b39 : v 39 := u4x0 h.g20.c3627 b40 b41 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c4005 b42 b40 b41
  have b75 : ¬ v 75 := u4x0 h.g21.c3762 b40 b41 b42
  have b62 : ¬ v 62 := u4x2 (d12812 v h) b41 b40 b42
  have b76 : ¬ v 76 := u4x0 h.g21.c3789 b41 b40 b42
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  have b64 : ¬ v 64 := u5x0 h.g40.c7387 b5 b77 b40 b91
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b82 : ¬ v 82 := u4x0 h.g6.c838 b5 b62 b69
  have b57 : ¬ v 57 := u5x0 h.g39.c7198 b5 b76 b40 b90
  have b83 : ¬ v 83 := u5x0 h.g26.c4438 b48 b55 b62 b69
  have b50 : ¬ v 50 := u4x1 (d11686 v h) b75 b89 b82
  have b22 : v 22 := u4x0 h.g12.c2386 b50 b57 b64
  have b63 : ¬ v 63 := u5x0 h.g34.c6220 b45 b76 b83 b90
  have b29 : v 29 := u4x0 h.g15.c3034 b50 b57 b64
  have b25 : ¬ v 25 := u3x0 (d13236 v h) (neg2 b22) (neg2 b39)
  have b28 : ¬ v 28 := u4x2 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b88 : ¬ v 88 := u5x0 h.g14.c2926 b25 b56 b63 b70
  exact u4x4 h.g46.c8161 b28 b35 b42 b88

theorem d14053 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 89 ∨ v 90 ∨ v 82 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b78 : ¬ v 78 := u4x1 (d11576 v h) b62 b69 b5
  have b77 : ¬ v 77 := u4x0 h.g21.c3798 b42 b54 b41
  have b76 : ¬ v 76 := u4x0 h.g21.c3771 b41 b54 b42
  have b83 : ¬ v 83 := u5x0 h.g26.c4438 b48 b55 b62 b69
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b64 : ¬ v 64 := u4x1 (d11600 v h) b77 b84 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b85 : ¬ v 85 := u4x3 (d11554 v h) b63 b5 b70
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d14054 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 70 ∨ ¬ v 35 ∨ v 89 ∨ v 82 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b75 : v 75 := u4x0 (d11686 v h) (neg2 b50) b89 b82
  have b6 : v 6 := u4x0 h.g42.c7578 b71 b41 b48
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  exact u4x4 h.g5.c649 (neg2 b75) b5 b61 b68

theorem d14055 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 35 ∨ v 89 ∨ v 82 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b50 : ¬ v 50 := u8x0 (d14054 v h) b70 (neg2 b35) b89 b82 b69 b48 b41
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b78 : ¬ v 78 := u4x3 (d11592 v h) (neg2 b64) b77 b43
  have b6 : v 6 := u5x1 h.g44.c7875 (neg2 b64) b77 b41 b48
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b34 : ¬ v 34 := u4x1 h.g0.c84 (neg2 b6) (neg2 b7) (neg2 b35)
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b29 : v 29 := u5x1 h.g17.c3337 (neg2 b85) b56 b34 b70
  have b76 : ¬ v 76 := u6x1 (d13433 v h) b41 b70 b42 (neg2 b29) b34
  exact u4x4 h.g30.c4926 (neg2 b63) b43 b76 b83

theorem d14056 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 90 ∨ v 82 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b35 : v 35 := u7x0 (d14053 v h) b89 b90 b82 b69 b48 b41
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b77 : v 77 := u7x0 (d14055 v h) (neg2 b35) b89 b82 b69 b48 b41
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b55 : ¬ v 55 := u4x2 h.g21.c3807 (neg2 b77) b42 b41
  have b62 : ¬ v 62 := u4x0 h.g48.c8503 b42 (neg2 b77) b90
  have b34 : v 34 := u4x1 h.g43.c7812 (neg2 b54) b41 b48
  have b78 : ¬ v 78 := u5x0 h.g25.c4309 b43 b55 b48 b69
  have b83 : ¬ v 83 := u5x0 h.g26.c4438 b48 b55 b62 b69
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b57 : ¬ v 57 := u5x0 h.g39.c7210 b5 b33 b83 b90
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b50 : v 50 := u4x1 h.g22.c4007 b43 b57 (neg2 b70)
  exact u4x4 (d11698 v h) (neg2 b50) b82 (neg2 b71) b43

theorem d14057 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 90 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u4x3 (d11665 v h) b69 (neg2 b78) b5
  have b62 : v 62 := u4x0 (d11576 v h) (neg2 b78) b69 b5
  exact u7x7 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b62) (neg2 b6)

theorem d14058 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 82 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b89 : v 89 := u6x0 (d14056 v h) b90 b82 b69 b48 b41
  have b78 : ¬ v 78 := u5x0 (d14057 v h) b90 b69 b48 b41
  have b33 : v 33 := u4x1 h.g38.c7103 b5 b78 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b50 : ¬ v 50 := u4x0 (d11698 v h) b82 (neg2 b71) b43
  have b56 : ¬ v 56 := u4x0 h.g28.c4746 b43 (neg2 b71) b82
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  exact u5x5 h.g8.c1013 (neg2 b89) b5 b56 (neg2 b57) (neg2 b64)

theorem d14059 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b76 : ¬ v 76 := u5x2 h.g44.c7856 (neg2 b56) b48 b41 (neg2 b90)
  have b78 : ¬ v 78 := u5x0 h.g25.c4318 b43 (neg2 b56) b48 b69
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b70 : ¬ v 70 := u4x3 h.g23.c4022 b43 (neg2 b56) b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4453 b48 (neg2 b56) b69
  have b63 : ¬ v 63 := u4x0 h.g30.c4926 b43 b76 b83
  have b85 : v 85 := u4x3 h.g38.c7093 b5 (neg2 b75) b78
  exact u4x4 (d11554 v h) b63 b5 b70 (neg2 b85)

theorem d14060 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 (d14059 v h) b69 b48 b41
  have b82 : v 82 := u5x1 (d14058 v h) b90 b69 b48 b41
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  exact u7x7 (d10172 v h) b90 b48 b42 b41 (neg2 b7) (neg2 b62) (neg2 b6)

theorem d14061 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 90 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b69 : v 69 := u3x0 (d14060 v h) b48 b41
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b62 : ¬ v 62 := u4x0 h.g48.c8503 b42 (neg2 b77) b90
  have b55 : ¬ v 55 := u5x2 h.g21.c3806 (neg2 b77) b42 b41 (neg2 b69)
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b34 : v 34 := u4x2 h.g45.c8028 (neg2 b69) b41 b48
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b57 : ¬ v 57 := u5x0 h.g39.c7195 b5 b76 (neg2 b82) b90
  have b64 : ¬ v 64 := u5x4 h.g6.c821 (neg2 b82) b5 b55 b62
  have b56 : ¬ v 56 := u4x1 h.g23.c4015 b43 b57 b64
  have b50 : v 50 := u4x1 h.g22.c4006 b43 b57 b64
  have b29 : v 29 := u4x0 h.g15.c3043 (neg2 b54) b57 b64
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b68 : ¬ v 68 := u4x0 h.g41.c7510 b33 (neg2 b82) b91
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b35 : v 35 := u4x3 h.g17.c3270 (neg2 b82) b33 b62
  have b71 : ¬ v 71 := u4x0 (d11616 v h) b68 b61 (neg2 b50)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d14062 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 82 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b50 : ¬ v 50 := u4x0 (d11698 v h) b82 (neg2 b71) b43
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d14063 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b69 : v 69 := u3x0 (d14060 v h) b48 b41
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b34 : v 34 := u4x2 h.g45.c8028 (neg2 b69) b41 b48
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b29 : v 29 := u4x1 h.g28.c4701 (neg2 b54) b82 b43
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b6 : v 6 := u4x0 (d14062 v h) b82 b48 b41
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b78 : v 78 := u4x2 h.g38.c7103 b5 b33 (neg2 b89)
  exact u4x4 h.g30.c4929 (neg2 b63) b43 b76 (neg2 b78)

theorem d14064 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b69 : v 69 := u3x0 (d14060 v h) b48 b41
  have b34 : v 34 := u4x2 h.g45.c8028 (neg2 b69) b41 b48
  have b54 : v 54 := u5x1 (d12381 v h) b41 (neg2 b69) b48 b42
  have b82 : v 82 := u3x0 (d14063 v h) b48 b41
  have b90 : v 90 := u4x1 (d14061 v h) (neg2 b82) b48 b41
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b64 : v 64 := u4x3 h.g23.c4021 b43 (neg2 b56) b48
  have b85 : v 85 := u4x3 h.g38.c7096 b5 (neg2 b75) (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7097 b5 (neg2 b75) (neg2 b82)
  have b6 : v 6 := u4x1 (d11672 v h) (neg2 b64) b5 (neg2 b85)
  have b35 : v 35 := u4x1 h.g47.c8296 (neg2 b54) b42 b89
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d14065 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b48 : v 48 := u2x0 (d14064 v h) b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b64 : ¬ v 64 := u4x0 (d11672 v h) b6 b5 (neg2 b85)
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b91 : v 91 := u4x3 h.g45.c8026 (neg2 b69) b41 b34
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b57 : v 57 := u4x2 h.g23.c4015 b43 (neg2 b56) b64
  have b76 : v 76 := u5x2 h.g39.c7195 (neg2 b57) b5 (neg2 b82) b90
  have b33 : v 33 := u5x2 h.g39.c7213 (neg2 b57) b5 (neg2 b82) b90
  have b68 : v 68 := u5x4 h.g5.c679 (neg2 b76) b6 b5 (neg2 b57)
  have b54 : v 54 := u4x2 h.g21.c3771 (neg2 b76) b41 b42
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  exact u5x5 h.g19.c3509 (neg2 b91) b35 (neg2 b54) b34 (neg2 b68)

theorem d14066 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : ¬ v 82 := u2x0 (d14065 v h) b41
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b48 : v 48 := u2x0 (d14064 v h) b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b64 : ¬ v 64 := u4x0 (d11672 v h) b6 b5 (neg2 b85)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b50 : ¬ v 50 := u4x1 (d11540 v h) b29 b82 b43
  exact u4x4 h.g15.c3040 b29 b50 b34 b64

theorem d14067 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b29 : v 29 := u2x0 (d14066 v h) b41
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b82 : ¬ v 82 := u2x0 (d14065 v h) b41
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b48 : v 48 := u2x0 (d14064 v h) b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b90 : ¬ v 90 := u4x3 h.g42.c7595 b6 b34 b41
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b83 : v 83 := u5x3 h.g39.c7210 (neg2 b57) b5 b33 b90
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b68 : ¬ v 68 := u4x3 h.g17.c3302 (neg2 b83) b34 b33
  have b91 : v 91 := u5x4 h.g45.c8023 (neg2 b69) b41 b34 (neg2 b83)
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  have b71 : ¬ v 71 := u4x1 (d11634 v h) (neg2 b57) b68 b5
  have b75 : ¬ v 75 := u4x0 h.g5.c652 b5 (neg2 b57) b68
  have b56 : v 56 := u4x2 h.g22.c3987 (neg2 b91) b42 b41
  have b78 : ¬ v 78 := u4x2 (d11641 v h) b76 (neg2 b57) b90
  have b89 : ¬ v 89 := u4x3 h.g38.c7085 b5 b71 b78
  exact u5x5 h.g28.c4735 (neg2 b56) b43 b75 b82 b89

theorem d14068 (v : Nat → Prop) (h : Inputs v) : v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected z
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u2x0 (d14044 v h) b41
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b40 : v 40 := u2x0 (d14052 v h) b41
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b42 : ¬ v 42 := u4x2 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b49)
  have b48 : v 48 := u2x0 (d14064 v h) b41
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b34 : ¬ v 34 := u4x1 (d11418 v h) (neg2 b7) (neg2 b40) (neg2 b48)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b64 : ¬ v 64 := u4x0 (d11672 v h) b6 b5 (neg2 b85)
  have b82 : ¬ v 82 := u2x0 (d14065 v h) b41
  have b57 : ¬ v 57 := u2x0 (d14067 v h) b41
  have b56 : ¬ v 56 := u4x1 h.g23.c4015 b43 b57 b64
  have b50 : v 50 := u4x1 h.g22.c4006 b43 b57 b64
  have b91 : ¬ v 91 := u4x0 h.g22.c3987 b42 b56 b41
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b68 : ¬ v 68 := u4x0 h.g45.c7999 b34 b41 b91
  exact u4x4 h.g5.c655 (neg2 b75) b5 b6 b68

theorem d14069 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 34 ∨ v 43 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b48 : v 48 := u5x4 h.g43.c7698 (neg2 b50) b6 b34 b82
  have b89 : v 89 := u5x4 h.g43.c7696 (neg2 b50) b6 b34 b82
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  exact u4x4 h.g38.c7100 b5 (neg2 b75) b40 (neg2 b89)

theorem d14070 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 91 ∨ v 40 ∨ ¬ v 57 ∨ v 34 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b90 : v 90 := u5x4 h.g39.c7207 (neg2 b57) b5 (neg2 b75) b40
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  have b78 : v 78 := u4x2 h.g42.c7589 b6 b34 (neg2 b90)
  exact u4x4 (d11665 v h) b69 (neg2 b78) b5 b6

theorem d14071 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 50 ∨ v 34 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u4x2 h.g23.c4012 b43 b50 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4009 b43 b50 b64
  have b57 : v 57 := u4x2 h.g22.c4006 b43 b50 b64
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b75 : ¬ v 75 := u7x0 (d14070 v h) b91 b40 (neg2 b57) b34 b6 b5
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b76 : v 76 := u5x2 h.g39.c7198 (neg2 b57) b5 b40 b90
  have b33 : v 33 := u5x2 h.g39.c7216 (neg2 b57) b5 b40 b90
  have b68 : v 68 := u5x4 h.g5.c679 (neg2 b76) b6 b5 (neg2 b57)
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b35 : v 35 := u4x1 h.g17.c3306 (neg2 b84) b55 b62
  have b49 : v 49 := u4x1 h.g26.c4467 (neg2 b84) b55 b62
  exact u4x4 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35) (neg2 b49)

theorem d14072 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b85 : ¬ v 85 := u4x3 (d11672 v h) (neg2 b64) b6 b5
  have b78 : ¬ v 78 := u4x0 (d11677 v h) (neg2 b64) b5 b6
  have b71 : ¬ v 71 := u4x0 (d11735 v h) (neg2 b64) b5 b6
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d14073 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 42 ∨ v 43 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b50 : ¬ v 50 := u6x0 (d14069 v h) b34 b43 b6 b82 b5
  exact u7x7 (d14071 v h) b64 b50 b34 b42 b43 b6 b5

theorem d14074 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 78 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u4x3 h.g42.c7572 b6 b71 b78
  have b90 : ¬ v 90 := u4x3 h.g42.c7571 b6 b71 b78
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  exact u5x5 h.g39.c7216 (neg2 b57) b5 b33 b40 b90

theorem d14075 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b34 : v 34 := u6x0 (d14073 v h) b42 b43 b6 b82 b5
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b50 : ¬ v 50 := u4x1 (d11540 v h) b29 b82 b43
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b48 : v 48 := u4x2 h.g23.c4012 b43 b50 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4009 b43 b50 b64
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : v 69 := u4x3 h.g7.c871 (neg2 b83) b6 b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  exact u4x4 h.g41.c7522 (neg2 b69) b40 b77 b91

theorem d14076 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 43 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b42 : v 42 := u5x0 (d14075 v h) b43 b6 b82 b5
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b54 : ¬ v 54 := u4x0 h.g28.c4701 b29 b82 b43
  have b50 : ¬ v 50 := u4x1 (d11540 v h) b29 b82 b43
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b71 : v 71 := u6x0 (d14074 v h) b78 (neg2 b57) (neg2 b34) b6 b5
  have b48 : v 48 := u4x2 h.g23.c4012 b43 b50 b64
  have b70 : ¬ v 70 := u5x4 h.g24.c4115 (neg2 b71) b43 b54 b61
  exact u2x2 (d11304 v h) b70 (neg2 b48)

theorem d14077 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b42 : v 42 := u5x0 (d14075 v h) b43 b6 b82 b5
  have b34 : ¬ v 34 := u5x0 (d14076 v h) b43 b6 b82 b5
  have b50 : ¬ v 50 := u6x0 (d14069 v h) b34 b43 b6 b82 b5
  have b48 : v 48 := u4x2 h.g23.c4012 b43 b50 b64
  have b57 : v 57 := u4x2 h.g22.c4006 b43 b50 b64
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b33 : v 33 := u6x2 (d11753 v h) b35 b49 b43 b34 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b71 : ¬ v 71 := u6x0 (d11360 v h) b54 b49 b43 b35 (neg2 b70)
  have b76 : v 76 := u5x2 h.g39.c7198 (neg2 b57) b5 b40 b90
  have b75 : ¬ v 75 := u5x2 h.g39.c7207 (neg2 b57) b5 b40 b90
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b68 : v 68 := u5x4 h.g5.c679 (neg2 b76) b6 b5 (neg2 b57)
  have b84 : v 84 := u4x2 h.g45.c7993 (neg2 b68) b34 b91
  have b83 : ¬ v 83 := u4x2 h.g45.c7996 (neg2 b68) b34 b91
  have b77 : ¬ v 77 := u8x5 (d13746 v h) (neg2 b68) b91 b34 b35 (neg2 b76) (neg2 b42) (neg2 b48)
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b39 : v 39 := u4x1 h.g36.c6658 (neg2 b55) b75 b89
  have b4 : v 4 := u9x2 (d10930 v h) b78 b83 (neg2 b47) b71 (neg2 b33) b34 (neg2 b57) b6
  exact u4x4 h.g0.c102 (neg2 b4) (neg2 b39) (neg2 b7) (neg2 b42)

theorem d14078 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u4x0 (d14077 v h) b6 b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b50 : ¬ v 50 := u5x0 h.g43.c7698 b6 b34 b82 b48
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b69 : v 69 := u4x0 (d11665 v h) (neg2 b78) b5 b6
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b35 : v 35 := u4x1 h.g19.c3501 (neg2 b91) b56 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b42 : ¬ v 42 := u3x1 (d13256 v h) (neg2 b35) (neg2 b29)
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  exact u5x5 h.g22.c3998 (neg2 b91) b42 b40 b63 (neg2 b69)

theorem d14079 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 75 ∨ v 77 ∨ v 42 ∨ ¬ v 57 ∨ v 29 ∨ v 40 ∨ v 6 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : v 69 := u4x0 (d11665 v h) (neg2 b78) b5 b6
  have b85 : ¬ v 85 := u4x3 (d11535 v h) (neg2 b57) (neg2 b78) b29
  have b89 : ¬ v 89 := u4x3 h.g41.c7523 (neg2 b69) b40 b77
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  exact u5x5 h.g16.c3143 (neg2 b78) b29 b55 b62 (neg2 b68)

theorem d14080 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 50 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b34 : v 34 := u4x0 (d14078 v h) b6 b82 b5
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b43 : v 43 := u4x0 (d14077 v h) b6 b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b78 : ¬ v 78 := u9x0 (d14079 v h) b75 b77 b42 (neg2 b57) b29 b40 b6 b5
  have b71 : v 71 := u6x0 (d14074 v h) b78 (neg2 b57) (neg2 b34) b6 b5
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b89 : ¬ v 89 := u5x4 h.g39.c7199 (neg2 b57) b5 b76 b40
  have b90 : v 90 := u5x4 h.g39.c7198 (neg2 b57) b5 b76 b40
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b83 : ¬ v 83 := u5x3 h.g45.c8033 (neg2 b70) b48 b77 (neg2 b90)
  have b84 : v 84 := u5x3 h.g45.c8030 (neg2 b70) b48 b77 (neg2 b90)
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b85 : ¬ v 85 := u4x2 (d11623 v h) b83 (neg2 b57) b29
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b62 : v 62 := u5x3 h.g17.c3305 (neg2 b84) b35 b55 (neg2 b68)
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b38 : v 38 := u4x0 h.g20.c3597 b40 (neg2 b62) b42
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b2 : v 2 := u4x0 h.g31.c5158 b30 b78 b85
  have b3 : v 3 := u4x0 h.g33.c5806 b31 b78 b85
  exact u4x4 h.g0.c91 (neg2 b2) (neg2 b37) (neg2 b3) (neg2 b38)

theorem d14081 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u4x0 (d14078 v h) b6 b82 b5
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b43 : v 43 := u4x0 (d14077 v h) b6 b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  have b42 : v 42 := u5x0 (d14080 v h) b50 b6 b82 b5
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b76 : ¬ v 76 := u5x2 (d12931 v h) b49 b82 b48 b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b90 : v 90 := u5x4 h.g39.c7198 (neg2 b57) b5 b76 b40
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b84 : v 84 := u5x3 h.g45.c8030 (neg2 b70) b48 b77 (neg2 b90)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d14082 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u4x0 (d14077 v h) b6 b82 b5
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b34 : v 34 := u4x0 (d14078 v h) b6 b82 b5
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b50 : v 50 := u4x0 (d14081 v h) b6 b82 b5
  have b85 : ¬ v 85 := u4x0 (d11717 v h) b29 b82 (neg2 b50)
  have b75 : v 75 := u5x2 h.g43.c7680 (neg2 b50) b6 b82 b48
  exact u4x4 h.g38.c7099 b5 (neg2 b75) b40 b85

theorem d14083 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 62 ∨ v 48 ∨ v 40 ∨ ¬ v 89 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : v 76 := u5x2 h.g39.c7199 (neg2 b57) b5 b40 (neg2 b89)
  have b70 : v 70 := u4x3 h.g8.c1030 (neg2 b89) b5 (neg2 b57)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b84 : v 84 := u4x3 h.g45.c8040 (neg2 b70) b48 (neg2 b76)
  exact u4x4 h.g17.c3315 (neg2 b84) b35 (neg2 b54) b62

theorem d14084 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 76 ∨ ¬ v 49 ∨ ¬ v 63 ∨ v 85 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b45 : v 45 := u4x1 h.g34.c6222 (neg2 b63) b76 b83
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  exact u7x7 (d13630 v h) b85 b3 b38 b4 b39 (neg2 b45) (neg2 b46)

theorem d14085 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 77 ∨ v 76 ∨ v 54 ∨ ¬ v 49 ∨ v 40 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b19 : v 19 := u5x1 h.g39.c7253 (neg2 b59) b76 b40 (neg2 b89)
  have b21 : v 21 := u4x1 h.g11.c1986 (neg2 b77) b54 (neg2 b59)
  exact u4x4 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b21) (neg2 b49)

theorem d14086 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 50 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b43 : v 43 := u4x3 (d11540 v h) b29 (neg2 b50) b82
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  exact u5x5 h.g33.c5889 (neg2 b50) b3 b31 b82 b45

theorem d14087 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 38 ∨ v 54 ∨ ¬ v 49 ∨ ¬ v 89 ∨ v 85 ∨ ¬ v 43 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  have b83 : v 83 := u6x0 (d14084 v h) b76 (neg2 b49) (neg2 b63) b85 (neg2 b43)
  have b77 : v 77 := u4x2 h.g45.c8034 (neg2 b70) b48 (neg2 b83)
  have b59 : ¬ v 59 := u7x0 (d14085 v h) (neg2 b77) b76 b54 (neg2 b49) b40 (neg2 b89)
  have b55 : v 55 := u5x2 h.g26.c4439 (neg2 b83) b48 b62 (neg2 b70)
  exact u4x4 h.g19.c3585 b38 (neg2 b55) b59 b42

theorem d14088 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 34 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b43 : v 43 := u4x3 (d11540 v h) b29 (neg2 b50) b82
  have b85 : ¬ v 85 := u4x0 (d11717 v h) b29 b82 (neg2 b50)
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b49 : v 49 := u4x1 h.g49.c8541 (neg2 b63) b35 b42
  have b57 : ¬ v 57 := u7x0 (d14083 v h) b62 b48 b40 (neg2 b89) b35 b5
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b38 : ¬ v 38 := u5x0 (d14086 v h) (neg2 b50) (neg2 b34) (neg2 b6) b82
  have b70 : ¬ v 70 := u8x0 (d14087 v h) b38 b54 (neg2 b49) (neg2 b89) b85 (neg2 b43) b42
  have b59 : v 59 := u4x2 h.g19.c3594 b38 b40 b42
  have b19 : v 19 := u5x1 h.g12.c2308 (neg2 b89) b56 (neg2 b59) b70
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b90 : v 90 := u5x4 h.g48.c8431 (neg2 b59) b21 b35 b42
  exact u5x5 h.g12.c2337 (neg2 b90) b20 b56 (neg2 b59) b21

theorem d14089 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 77 ∨ ¬ v 43 ∨ ¬ v 57 ∨ v 35 ∨ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b62 : ¬ v 62 := u4x2 h.g20.c3597 b38 b40 b42
  have b59 : v 59 := u4x2 h.g19.c3594 b38 b40 b42
  have b89 : ¬ v 89 := u7x4 (d14083 v h) (neg2 b57) b62 b48 b40 b35 b5
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b68 : v 68 := u5x1 (d10391 v h) (neg2 b57) b78 b5 b70
  have b85 : ¬ v 85 := u4x2 (d11658 v h) (neg2 b57) b5 b70
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b64 : ¬ v 64 := u4x0 (d11653 v h) (neg2 b57) b5 (neg2 b71)
  have b49 : v 49 := u4x1 h.g49.c8541 (neg2 b63) b35 b42
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1759 b15 b19 (neg2 b59) b64

theorem d14090 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 34 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b50 : ¬ v 50 := u4x0 (d14088 v h) (neg2 b34) b82 b5
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b38 : v 38 := u8x0 (d14089 v h) b77 (neg2 b43) (neg2 b57) b35 b29 b42 b5
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  have b78 : v 78 := u4x2 h.g33.c5808 b3 b31 b45
  have b66 : v 66 := u4x3 h.g4.c490 b3 b5 (neg2 b57)
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b90 : v 90 := u4x2 (d11718 v h) (neg2 b57) (neg2 b78) b29
  have b20 : v 20 := u4x1 h.g12.c2339 (neg2 b90) b56 (neg2 b66)
  have b91 : v 91 := u4x3 h.g41.c7522 (neg2 b69) b40 b77
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  exact u4x4 h.g46.c8135 b21 b35 b42 (neg2 b91)

theorem d14092 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 78 ∨ ¬ v 57 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u4x3 (d11653 v h) (neg2 b64) (neg2 b57) b5
  have b85 : ¬ v 85 := u4x2 (d11739 v h) (neg2 b64) (neg2 b57) b5
  exact u4x4 h.g38.c7084 b5 b71 b78 b85

theorem d14093 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b29 : ¬ v 29 := u3x2 (d13238 v h) (neg2 b41) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b50 : ¬ v 50 := u4x0 (d14088 v h) (neg2 b34) b82 b5
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b43 : ¬ v 43 := u4x0 (d14090 v h) (neg2 b34) b82 b5
  have b56 : ¬ v 56 := u4x0 h.g28.c4755 b43 b29 b82
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b64 : ¬ v 64 := u4x0 (d14092 v h) b78 (neg2 b57) b5
  have b48 : v 48 := u4x2 h.g23.c4012 b43 b50 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4009 b43 b50 b64
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b85 : v 85 := u5x3 (d12058 v h) b33 b40 (neg2 b6) (neg2 b48)
  exact u5x5 h.g17.c3333 (neg2 b85) b29 b56 b63 b35

theorem d14094 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 64 ∨ v 78 ∨ ¬ v 48 ∨ v 43 ∨ v 34 ∨ ¬ v 6 ∨ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b39 : ¬ v 39 := u6x0 (d13333 v h) (neg2 b41) b78 (neg2 b29) (neg2 b48) (neg2 b6)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b22 : v 22 := u4x0 h.g12.c2389 b50 (neg2 b60) b64
  have b27 : ¬ v 27 := u3x1 (d13235 v h) (neg2 b22) (neg2 b41)
  have b28 : ¬ v 28 := u4x2 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  have b76 : v 76 := u5x2 h.g48.c8442 (neg2 b60) b28 b42 b49
  exact u4x4 h.g13.c2610 (neg2 b76) b27 b54 b28

theorem d14095 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 57 ∨ ¬ v 48 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b68 : v 68 := u4x3 h.g5.c652 (neg2 b75) b5 (neg2 b57)
  have b90 : v 90 := u5x4 h.g39.c7207 (neg2 b57) b5 (neg2 b75) b40
  have b56 : v 56 := u4x2 h.g18.c3473 (neg2 b90) b34 (neg2 b68)
  have b84 : v 84 := u4x2 h.g45.c7994 (neg2 b68) b34 (neg2 b90)
  exact u4x4 h.g26.c4476 (neg2 b84) b49 (neg2 b56) b62

theorem d14096 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 57 ∨ ¬ v 48 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b50 : ¬ v 50 := u6x0 (d14095 v h) (neg2 b57) (neg2 b48) b43 b82 b5
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b64 : ¬ v 64 := u4x0 (d14092 v h) b78 (neg2 b57) b5
  exact u8x8 (d14094 v h) b50 b64 b78 (neg2 b48) b43 b34 (neg2 b6) b82

theorem d14097 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 48 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b50 : ¬ v 50 := u6x0 (d14095 v h) (neg2 b57) (neg2 b48) b43 b82 b5
  have b63 : ¬ v 63 := u4x2 h.g23.c4010 b43 b50 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b78 : v 78 := u6x0 (d14096 v h) (neg2 b57) (neg2 b48) b43 b82 b5
  have b77 : v 77 := u5x2 h.g31.c5116 (neg2 b70) b43 (neg2 b78) b91
  have b55 : v 55 := u6x1 (d14017 v h) (neg2 b78) b42 b43 (neg2 b70) b49
  exact u4x4 h.g47.c8316 (neg2 b55) b42 (neg2 b77) b49

theorem d14098 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 62 ∨ ¬ v 29 ∨ v 57 ∨ v 49 ∨ ¬ v 70 ∨ v 43 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b64 : ¬ v 64 := u4x0 (d11727 v h) b62 (neg2 b78) (neg2 b50)
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  exact u7x7 (d12543 v h) (neg2 b77) b49 (neg2 b29) b64 b57 (neg2 b35) b42

theorem d14099 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 85 ∨ ¬ v 29 ∨ ¬ v 50 ∨ v 57 ∨ ¬ v 35 ∨ v 49 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b64 : v 64 := u7x3 (d12543 v h) (neg2 b77) b49 (neg2 b29) b57 (neg2 b35) b42
  exact u4x4 (d11555 v h) (neg2 b64) b63 (neg2 b85) (neg2 b50)

theorem d14100 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b57 : ¬ v 57 := u5x0 (d14097 v h) (neg2 b48) b43 b82 b5
  have b56 : ¬ v 56 := u4x1 h.g23.c4017 b43 b57 b49
  have b50 : v 50 := u4x1 h.g22.c4008 b43 b57 b49
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b78 : ¬ v 78 := u8x0 (d14098 v h) b62 (neg2 b29) b57 b49 (neg2 b70) b43 b42
  have b39 : ¬ v 39 := u6x0 (d13333 v h) (neg2 b41) b78 (neg2 b29) (neg2 b48) (neg2 b6)
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b77 : ¬ v 77 := u8x0 (d14099 v h) (neg2 b85) (neg2 b29) (neg2 b50) b57 (neg2 b35) b49 b42
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b46 : v 46 := u4x1 h.g38.c7065 (neg2 b70) b77 b39
  have b55 : v 55 := u4x2 h.g26.c4467 (neg2 b84) b49 b62
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b32 : v 32 := u4x2 h.g36.c6676 (neg2 b55) b39 b89
  have b74 : ¬ v 74 := u4x2 h.g36.c6667 (neg2 b55) b39 b89
  have b88 : ¬ v 88 := u4x3 h.g34.c6437 b4 b71 b78
  have b90 : v 90 := u11x8 (d13376 v h) (neg2 b32) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b42 (neg2 b29)
  have b28 : v 28 := u4x0 h.g46.c8143 b74 b42 b88
  have b68 : ¬ v 68 := u4x3 h.g18.c3473 (neg2 b90) b34 b56
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b83 : ¬ v 83 := u4x2 h.g43.c7672 b27 b34 b88
  have b76 : ¬ v 76 := u4x0 h.g13.c2608 b27 b54 b68
  exact u5x5 h.g29.c4845 (neg2 b60) b22 b76 b83 b43

theorem d14101 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 83 ∨ v 76 ∨ ¬ v 35 ∨ v 49 ∨ ¬ v 29 ∨ v 43 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b60 : v 60 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u5x1 h.g48.c8442 (neg2 b60) b76 b42 b49
  have b22 : v 22 := u5x1 h.g29.c4845 (neg2 b60) b76 b83 b43
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d14102 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 89 ∨ ¬ v 29 ∨ ¬ v 50 ∨ ¬ v 6 ∨ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b32 : ¬ v 32 := u3x0 (d13230 v h) (neg2 b39) (neg2 b29)
  exact u5x5 h.g35.c6535 (neg2 b50) b4 b32 b82 b89

theorem d14103 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 39 ∨ v 89 ∨ v 40 ∨ ¬ v 75 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 50 ∨ v 54 ∨ v 48 ∨ v 43 ∨ v 34 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b88 : ¬ v 88 := u4x3 h.g34.c6443 b4 b71 b39
  have b46 : v 46 := u4x3 h.g34.c6444 b4 b71 b39
  have b32 : v 32 := u5x2 h.g35.c6541 (neg2 b50) b4 b39 b89
  have b74 : ¬ v 74 := u5x2 h.g35.c6532 (neg2 b50) b4 b39 b89
  have b33 : ¬ v 33 := u4x2 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b47)
  have b28 : v 28 := u4x0 h.g46.c8143 b74 b42 b88
  have b35 : v 35 := u5x0 (d9186 v h) (neg2 b75) b33 (neg2 b61) b34
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  have b70 : v 70 := u5x4 h.g18.c3487 (neg2 b90) b34 b33 (neg2 b61)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  exact u5x5 h.g29.c4845 (neg2 b60) b22 b76 b83 b43

theorem d14104 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 61 ∨ v 56 ∨ v 34 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  exact u4x4 h.g48.c8485 (neg2 b61) b35 b42 b90

theorem d14105 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 50 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b39 : ¬ v 39 := u6x0 (d14102 v h) b89 (neg2 b29) (neg2 b50) (neg2 b6) b82
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b4 : v 4 := u13x0 (d14103 v h) b39 b89 b40 (neg2 b75) b71 (neg2 b29) (neg2 b50) b54 b48 b43 b34 b42
  have b35 : v 35 := u5x0 (d14104 v h) (neg2 b61) b56 b34 b42
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  have b90 : v 90 := u4x3 h.g37.c6838 (neg2 b61) b32 b39
  have b46 : v 46 := u4x3 h.g37.c6840 (neg2 b61) b32 b39
  have b70 : v 70 := u4x3 h.g18.c3472 (neg2 b90) b34 b56
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  exact u8x8 (d14101 v h) (neg2 b60) b83 b76 (neg2 b35) b49 (neg2 b29) b43 b42

theorem d14106 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ ¬ v 4 ∨ v 33 ∨ ¬ v 75 ∨ v 48 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b46 : v 46 := u5x4 h.g36.c6822 (neg2 b61) b32 b76 b39
  have b90 : v 90 := u4x3 h.g37.c6838 (neg2 b61) b32 b39
  have b49 : ¬ v 49 := u4x3 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7)
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b25 : ¬ v 25 := u4x1 h.g0.c59 (neg2 b4) (neg2 b6) (neg2 b27)
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  exact u5x5 h.g37.c6982 (neg2 b67) b25 b77 b39 b91

theorem d14107 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ ¬ v 75 ∨ ¬ v 50 ∨ v 56 ∨ v 34 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b61 : ¬ v 61 := u5x3 (d9186 v h) b35 (neg2 b75) b33 b34
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  exact u5x5 h.g5.c640 (neg2 b75) b5 (neg2 b50) b61 b68

theorem d14108 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 35 ∨ v 33 ∨ ¬ v 75 ∨ v 48 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b32 : v 32 := u7x0 (d14106 v h) (neg2 b4) b33 (neg2 b75) b48 b82 b5
  exact u4x4 h.g0.c81 (neg2 b4) (neg2 b32) (neg2 b7) (neg2 b35)

theorem d14109 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 50 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b40 : v 40 := u5x0 (d14105 v h) (neg2 b50) b43 b82 b5
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b35 : v 35 := u7x0 (d14107 v h) b33 (neg2 b75) (neg2 b50) b56 b34 b5
  have b4 : ¬ v 4 := u7x0 (d14108 v h) (neg2 b35) b33 (neg2 b75) b48 b82 b5
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b85 : v 85 := u6x0 (d13435 v h) (neg2 b32) (neg2 b7) b71 (neg2 b35) (neg2 b29)
  have b46 : v 46 := u4x3 h.g34.c6444 b4 b71 b39
  have b49 : ¬ v 49 := u4x3 h.g3.c417 (neg2 b32) (neg2 b46) (neg2 b35)
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : v 70 := u8x4 (d12570 v h) (neg2 b85) b82 b5 (neg2 b7) b49 b48 b42
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b60 : ¬ v 60 := u8x0 (d14101 v h) b83 b76 (neg2 b35) b49 (neg2 b29) b43 b42
  exact u4x4 h.g20.c3612 b39 (neg2 b55) b60 b42

theorem d14110 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b29 : v 29 := u4x0 (d11540 v h) (neg2 b50) b82 b43
  have b71 : ¬ v 71 := u4x2 (d11698 v h) (neg2 b50) b82 b43
  have b75 : v 75 := u4x0 (d11721 v h) (neg2 b50) b43 b82
  have b40 : v 40 := u5x0 (d14105 v h) (neg2 b50) b43 b82 b5
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b35 : v 35 := u7x0 (d14107 v h) b33 (neg2 b75) (neg2 b50) b56 b34 b5
  have b4 : ¬ v 4 := u7x0 (d14108 v h) (neg2 b35) b33 (neg2 b75) b48 b82 b5
  have b32 : ¬ v 32 := u5x0 (d14109 v h) (neg2 b50) b43 b82 b5
  have b89 : v 89 := u5x4 h.g35.c6535 (neg2 b50) b4 b32 b82
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b70 : v 70 := u6x4 (d13382 v h) (neg2 b89) b5 b34 (neg2 b29) b71
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  exact u5x5 h.g40.c7301 (neg2 b61) b33 b76 b83 (neg2 b89)

theorem d14111 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 4 ∨ v 57 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : ¬ v 32 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b50 : ¬ v 50 := u4x0 (d14110 v h) b43 b82 b5
  have b70 : ¬ v 70 := u4x3 h.g22.c4007 b43 b50 b57
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b49 : v 49 := u4x3 h.g22.c4008 b43 b50 b57
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b35 : v 35 := u9x5 (d13570 v h) b32 b82 b56 b70 b42 b34 (neg2 b6) b48
  have b88 : ¬ v 88 := u5x0 h.g18.c3418 b32 b56 b34 b70
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b22 : v 22 := u4x0 h.g12.c2387 b50 b57 (neg2 b67)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b27 : ¬ v 27 := u3x1 (d13235 v h) (neg2 b22) (neg2 b41)
  have b81 : ¬ v 81 := u5x0 h.g6.c812 b4 b5 b62 (neg2 b64)
  exact u4x4 h.g43.c7669 b27 b34 b81 b88

theorem d14112 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 4 ∨ v 90 ∨ ¬ v 64 ∨ v 48 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b60 : v 60 := u4x2 h.g4.c515 b4 b5 (neg2 b64)
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b28 : v 28 := u5x1 h.g48.c8440 (neg2 b60) b76 b42 b90
  have b81 : ¬ v 81 := u5x0 h.g6.c812 b4 b5 b62 (neg2 b64)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  exact u4x4 h.g43.c7671 b27 b34 b81 b48

theorem d14113 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 83 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 32 ∨ v 90 ∨ ¬ v 49 ∨ ¬ v 64 ∨ v 54 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b46 : ¬ v 46 := u4x1 h.g3.c417 (neg2 b32) (neg2 b35) (neg2 b49)
  have b29 : v 29 := u4x0 h.g15.c3059 b33 b34 (neg2 b68)
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b18 : ¬ v 18 := u4x0 h.g2.c270 (neg2 b32) (neg2 b21) (neg2 b35)
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b39 : ¬ v 39 := u3x1 (d13230 v h) (neg2 b32) (neg2 b29)
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  have b73 : v 73 := u4x1 h.g35.c6498 b18 b39 b46
  exact u5x5 h.g5.c578 (neg2 b73) b3 b54 b61 (neg2 b64)

theorem d14114 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 57 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b50 : ¬ v 50 := u4x0 (d14110 v h) b43 b82 b5
  have b70 : ¬ v 70 := u4x3 h.g22.c4007 b43 b50 b57
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b49 : v 49 := u4x3 h.g22.c4008 b43 b50 b57
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b32 : v 32 := u6x0 (d14111 v h) b4 b57 b43 b82 b5
  have b76 : v 76 := u7x0 (d14112 v h) b4 b90 (neg2 b64) b48 b82 b5
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b21 : v 21 := u6x0 (d13477 v h) (neg2 b76) b54 b50 (neg2 b41) b57
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b35 : ¬ v 35 := u10x0 (d14113 v h) b83 (neg2 b21) (neg2 b68) (neg2 b32) b90 (neg2 b49) (neg2 b64) b54 b34
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b89 : ¬ v 89 := u5x0 h.g12.c2311 b19 b56 b20 b70
  exact u4x4 h.g47.c8323 (neg2 b55) b42 b35 b89

theorem d14115 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 46 ∨ v 39 ∨ ¬ v 49 ∨ v 70 ∨ ¬ v 64 ∨ v 57 ∨ v 50 ∨ v 56 ∨ v 54 ∨ v 48 ∨ v 34 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b21 : v 21 := u6x0 (d13477 v h) (neg2 b76) b54 b50 (neg2 b41) b57
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b32 : v 32 := u4x1 h.g37.c7029 (neg2 b68) b39 b46
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b35 : ¬ v 35 := u10x0 (d14113 v h) b83 (neg2 b21) (neg2 b68) (neg2 b32) b90 (neg2 b49) (neg2 b64) b54 b34
  have b89 : ¬ v 89 := u5x0 h.g12.c2311 b19 b56 b20 b70
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  exact u4x4 h.g47.c8323 (neg2 b55) b42 b35 b89

theorem d14116 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b50 : ¬ v 50 := u4x0 (d14110 v h) b43 b82 b5
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b64 : v 64 := u4x3 h.g22.c4006 b43 b50 b57
  have b70 : ¬ v 70 := u4x3 h.g22.c4007 b43 b50 b57
  have b49 : v 49 := u4x3 h.g22.c4008 b43 b50 b57
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b4 : v 4 := u5x0 (d14114 v h) b57 b43 b82 b5
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b76 : ¬ v 76 := u13x0 (d14115 v h) b46 b39 (neg2 b49) b70 (neg2 b64) b57 b50 b56 b54 b48 b34 (neg2 b6)
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b63 : ¬ v 63 := u5x0 h.g37.c6874 b46 b76 b39 b90
  have b78 : ¬ v 78 := u4x3 (d11737 v h) (neg2 b64) b62 b5
  have b85 : ¬ v 85 := u4x3 (d11554 v h) b63 b5 b70
  have b91 : ¬ v 91 := u5x0 h.g22.c3979 b42 b56 b63 b70
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b84 : v 84 := u4x2 (d11702 v h) (neg2 b71) (neg2 b64) b91
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b61 : v 61 := u4x3 (d11610 v h) (neg2 b71) (neg2 b64) b54
  exact u5x5 h.g48.c8464 (neg2 b61) b35 b76 (neg2 b84) b90

theorem d14117 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 57 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b78 : ¬ v 78 := u4x2 (d11740 v h) (neg2 b64) (neg2 b57) b5
  exact u4x4 (d14092 v h) (neg2 b64) b78 (neg2 b57) b5

theorem d14118 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b48 : ¬ v 48 := u4x0 (d14100 v h) b43 b82 b5
  have b50 : ¬ v 50 := u4x0 (d14110 v h) b43 b82 b5
  have b57 : v 57 := u4x0 (d14116 v h) b43 b82 b5
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  exact u3x3 (d14117 v h) (neg2 b64) (neg2 b57) b5

theorem d14119 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 57 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b90 : v 90 := u5x4 h.g39.c7216 (neg2 b57) b5 b33 b40
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b70 : v 70 := u4x3 h.g18.c3472 (neg2 b90) b34 b56
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  exact u4x4 (d11642 v h) (neg2 b57) b76 b83 (neg2 b85)

theorem d14120 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b64 : ¬ v 64 := u3x0 (d14117 v h) (neg2 b57) b5
  have b33 : v 33 := u4x0 (d14119 v h) (neg2 b57) b82 b5
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 h.g39.c7199 (neg2 b57) b5 b40 (neg2 b89)
  have b70 : v 70 := u4x3 h.g8.c1030 (neg2 b89) b5 (neg2 b57)
  exact u5x5 h.g25.c4253 (neg2 b76) b48 b54 (neg2 b63) (neg2 b70)

theorem d14121 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 76 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  have b85 : ¬ v 85 := u5x0 h.g17.c3338 b29 b56 b34 (neg2 b68)
  have b32 : v 32 := u9x0 (d13570 v h) b82 b56 b70 b42 b35 b34 (neg2 b6) b48
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b39 : v 39 := u4x1 h.g36.c6660 (neg2 b55) b75 b46
  have b4 : v 4 := u5x1 h.g35.c6519 (neg2 b50) b75 b82 b46
  exact u4x4 h.g0.c101 (neg2 b4) (neg2 b39) (neg2 b6) (neg2 b41)

theorem d14122 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b49 : v 49 := u4x3 h.g25.c4257 (neg2 b76) b48 b54
  have b84 : v 84 := u4x2 h.g45.c7995 (neg2 b68) b34 b48
  have b90 : ¬ v 90 := u4x0 h.g18.c3473 b34 b56 (neg2 b68)
  have b33 : ¬ v 33 := u4x0 (d14121 v h) (neg2 b76) b82 b5
  have b29 : v 29 := u4x0 h.g15.c3059 b33 b34 (neg2 b68)
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b35 : v 35 := u5x1 h.g17.c3323 (neg2 b84) b33 b62 (neg2 b68)
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d14123 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 29 ∨ v 33 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : v 70 := u8x4 (d12570 v h) (neg2 b85) b82 b5 (neg2 b7) b49 b48 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b32 : ¬ v 32 := u5x0 (d12776 v h) b77 (neg2 b43) (neg2 b70) (neg2 b29)
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b81 : ¬ v 81 := u5x0 h.g16.c3247 b32 b33 b34 b69
  have b22 : v 22 := u5x1 h.g14.c2846 (neg2 b85) b56 b63 (neg2 b67)
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  exact u3x3 (d13235 v h) (neg2 b22) (neg2 b27) (neg2 b41)

theorem d14124 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 33 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b89 : ¬ v 89 := u4x3 h.g38.c7109 b5 b33 b40
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b76 : ¬ v 76 := u3x0 (d14122 v h) b82 b5
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b49 : v 49 := u5x0 (d14123 v h) (neg2 b29) b33 b82 b5
  have b35 : ¬ v 35 := u4x2 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3330 b35 b33 b34
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b63 : ¬ v 63 := u8x3 (d12715 v h) b35 b76 b90 (neg2 b47) b55 b34 (neg2 b29)
  exact u4x4 (d11554 v h) b63 b5 b70 (neg2 b85)

theorem d14125 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b76 : ¬ v 76 := u3x0 (d14122 v h) b82 b5
  have b57 : ¬ v 57 := u3x0 (d14120 v h) b82 b5
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b29 : ¬ v 29 := u4x0 (d14124 v h) b33 b82 b5
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b70 : v 70 := u5x4 h.g18.c3355 (neg2 b85) b29 b33 b34
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b78 : ¬ v 78 := u4x1 (d11713 v h) (neg2 b64) (neg2 b85) b29
  have b91 : v 91 := u5x4 h.g41.c7405 (neg2 b64) b5 b33 b40
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b49 : v 49 := u5x1 h.g49.c8522 (neg2 b63) b76 b42 (neg2 b91)
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b44 : v 44 := u4x1 h.g32.c5574 (neg2 b63) b76 b83
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b32 : ¬ v 32 := u4x0 h.g3.c417 (neg2 b46) (neg2 b35) (neg2 b49)
  have b30 : ¬ v 30 := u4x0 h.g3.c410 (neg2 b44) (neg2 b35) (neg2 b49)
  have b60 : v 60 := u4x2 h.g4.c515 b4 b5 (neg2 b64)
  have b81 : ¬ v 81 := u5x0 h.g6.c812 b4 b5 b62 (neg2 b64)
  have b88 : ¬ v 88 := u4x3 h.g35.c6455 b4 b32 b78
  have b28 : v 28 := u4x1 h.g15.c3012 (neg2 b91) b56 (neg2 b60)
  exact u7x7 (d12740 v h) b30 b88 b81 (neg2 b28) b83 (neg2 b63) (neg2 b49)

theorem d14126 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b33 : v 33 := u3x0 (d14125 v h) b82 b5
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b57 : ¬ v 57 := u3x0 (d14120 v h) b82 b5
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b50 : ¬ v 50 := u4x1 (d11716 v h) b89 b82 b29
  have b64 : ¬ v 64 := u5x0 h.g40.c7387 b5 b77 b40 b91
  exact u4x4 h.g15.c3034 b29 b50 b57 b64

theorem d14127 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : v 6 := u3x0 (d14082 v h) b82 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b34 : ¬ v 34 := u3x0 (d14093 v h) b82 b5
  have b43 : v 43 := u3x0 (d14118 v h) b82 b5
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b76 : ¬ v 76 := u3x0 (d14122 v h) b82 b5
  have b33 : v 33 := u3x0 (d14125 v h) b82 b5
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b49 : v 49 := u3x0 (d14126 v h) b82 b5
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b85 : ¬ v 85 := u5x0 h.g17.c3339 b29 b56 b34 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b89 : v 89 := u4x0 (d11716 v h) (neg2 b50) b82 b29
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b68 : v 68 := u4x1 (d11616 v h) (neg2 b71) b61 (neg2 b50)
  have b83 : v 83 := u6x0 (d14084 v h) b76 (neg2 b49) (neg2 b63) b85 (neg2 b43)
  exact u4x4 h.g45.c7998 (neg2 b68) b34 (neg2 b83) b48

theorem d14128 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 61 ∨ v 64 ∨ v 57 ∨ ¬ v 71 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u5x3 (d14104 v h) b35 (neg2 b61) b56 b42
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b87 : ¬ v 87 := u5x0 h.g18.c3390 b31 b56 (neg2 b61) b35
  have b52 : v 52 := u4x1 h.g15.c3093 b31 (neg2 b61) b35
  have b78 : v 78 := u4x2 h.g33.c5806 b3 b31 b85
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  have b15 : v 15 := u4x0 h.g10.c1747 (neg2 b52) b57 b64
  have b43 : v 43 := u3x2 (d10871 v h) (neg2 b71) (neg2 b78)
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d14129 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 91 ∨ v 54 ∨ ¬ v 69 ∨ ¬ v 89 ∨ v 40 ∨ v 42 ∨ ¬ v 49 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b77 : v 77 := u4x2 h.g41.c7523 (neg2 b69) b40 (neg2 b89)
  have b59 : v 59 := u4x2 h.g19.c3594 b38 b40 b42
  have b73 : ¬ v 73 := u4x2 h.g34.c6397 (neg2 b69) b38 b91
  have b21 : v 21 := u4x1 h.g11.c1986 (neg2 b77) b54 (neg2 b59)
  have b19 : v 19 := u4x0 h.g38.c7142 b73 (neg2 b82) (neg2 b89)
  exact u4x4 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b21) (neg2 b49)

theorem d14130 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 40 ∨ ¬ v 63 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b75 : ¬ v 75 := u4x1 h.g38.c7100 b5 b40 (neg2 b89)
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b57 : ¬ v 57 := u7x0 (d14083 v h) b62 b48 b40 (neg2 b89) b35 b5
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b77 : v 77 := u4x2 h.g41.c7523 (neg2 b69) b40 (neg2 b89)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b85 : ¬ v 85 := u5x0 h.g17.c3336 b29 b56 (neg2 b61) b35
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b38 : v 38 := u9x0 (d14129 v h) b91 b54 (neg2 b69) (neg2 b89) b40 b42 (neg2 b49) (neg2 b82)
  have b6 : ¬ v 6 := u11x1 (d14128 v h) (neg2 b38) b85 (neg2 b61) b64 b57 (neg2 b71) b42 (neg2 b49) b35 b56
  have b70 : v 70 := u5x4 h.g8.c1015 (neg2 b89) b5 b56 b6
  have b76 : ¬ v 76 := u7x0 (d11912 v h) b29 (neg2 b70) b62 b35 b48 b6
  have b83 : ¬ v 83 := u5x3 h.g43.c7682 (neg2 b50) b6 b75 (neg2 b90)
  have b43 : v 43 := u5x1 h.g24.c4121 (neg2 b71) b54 b48 (neg2 b70)
  exact u6x6 (d14084 v h) b83 b76 (neg2 b49) (neg2 b63) b85 (neg2 b43)

theorem d14131 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 68 ∨ v 55 ∨ v 35 ∨ v 56 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : ¬ v 91 := u4x0 h.g19.c3498 b35 b56 (neg2 b61)
  have b84 : ¬ v 84 := u5x0 h.g17.c3308 b35 b55 (neg2 b61) (neg2 b68)
  exact u4x4 h.g31.c5077 (neg2 b68) b29 b84 b91

theorem d14132 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 6 ∨ v 55 ∨ v 54 ∨ v 40 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b61 : ¬ v 61 := u6x0 (d14131 v h) (neg2 b68) b55 b35 b56 b29
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b91 : v 91 := u5x4 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b76 : ¬ v 76 := u7x2 (d9679 v h) b6 b55 b62 b85 b29 b5
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b43 : v 43 := u5x4 h.g31.c5070 (neg2 b68) b29 (neg2 b71) b84
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b57 : v 57 := u4x2 h.g10.c1756 b15 b19 b64
  exact u5x5 h.g39.c7198 (neg2 b57) b5 b76 b40 b90

theorem d14133 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 55 ∨ v 54 ∨ v 40 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b85 : v 85 := u12x0 (d14132 v h) b6 b55 b54 b40 b42 (neg2 b49) b35 b56 b29 b48 b5
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b61 : ¬ v 61 := u5x3 h.g17.c3336 (neg2 b85) b29 b56 b35
  have b83 : ¬ v 83 := u4x0 h.g26.c4445 b48 b55 (neg2 b70)
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b91 : v 91 := u5x4 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82)
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  exact u5x5 (d8664 v h) b42 b35 b83 (neg2 b84) (neg2 b91)

theorem d14134 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 6 ∨ v 40 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b28 : v 28 := u4x0 h.g46.c8162 b35 b42 (neg2 b91)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b22 : v 22 := u4x0 h.g12.c2410 b26 b27 b64
  have b15 : v 15 := u4x0 h.g10.c1762 b19 b20 b64
  exact u4x4 h.g2.c237 (neg2 b15) (neg2 b22) (neg2 b21) (neg2 b28)

theorem d14135 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 91 ∨ ¬ v 6 ∨ v 89 ∨ v 40 ∨ ¬ v 63 ∨ v 42 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b83 : ¬ v 83 := u5x0 h.g26.c4441 b48 b55 (neg2 b63) b69
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b43 : v 43 := u4x1 h.g30.c4944 (neg2 b63) b29 b83
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b78 : ¬ v 78 := u4x3 (d11742 v h) b75 (neg2 b50) b89
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b44 : ¬ v 44 := u3x0 (d13259 v h) (neg2 b37) (neg2 b43)
  have b34 : v 34 := u4x1 h.g18.c3474 (neg2 b90) b56 b35
  have b30 : v 30 := u4x1 h.g31.c5160 b2 b78 b44
  exact u4x4 h.g3.c388 (neg2 b30) (neg2 b37) (neg2 b34) (neg2 b41)

theorem d14136 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 63 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b89 : ¬ v 89 := u10x0 (d14130 v h) b40 (neg2 b63) b42 (neg2 b49) b35 b56 b29 b48 b5
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b6 : v 6 := u11x0 (d14133 v h) b55 b54 b40 b42 (neg2 b49) b35 b56 b29 b48 b5
  have b91 : ¬ v 91 := u7x0 (d14134 v h) (neg2 b6) b40 b42 (neg2 b49) b35 b5
  have b61 : v 61 := u12x0 (d14135 v h) b91 (neg2 b6) b89 b40 (neg2 b63) b42 b35 b56 b29 b48 b5
  have b85 : ¬ v 85 := u5x0 h.g17.c3336 b29 b56 (neg2 b61) b35
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3309 b35 b55 (neg2 b61)
  have b68 : ¬ v 68 := u6x1 (d14131 v h) (neg2 b61) b55 b35 b56 b29
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b57 : ¬ v 57 := u4x0 (d11634 v h) (neg2 b71) b68 b5
  have b38 : ¬ v 38 := u11x0 (d14128 v h) (neg2 b6) b85 (neg2 b61) b64 b57 (neg2 b71) b42 (neg2 b49) b35 b56
  have b3 : v 3 := u5x1 h.g33.c5875 (neg2 b50) b75 b38 b89
  have b45 : v 45 := u4x1 h.g34.c6228 (neg2 b63) b76 b38
  exact u4x4 h.g1.c120 (neg2 b3) (neg2 b45) (neg2 b7) (neg2 b49)

theorem d14137 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b40 : v 40 := u9x0 (d14136 v h) (neg2 b63) b42 (neg2 b49) b35 b56 b29 b48 b5
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b85 : ¬ v 85 := u5x0 h.g17.c3339 b29 b56 b34 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  exact u5x5 h.g24.c4120 (neg2 b71) b43 b54 b48 b68

theorem d14138 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 63 ∨ v 42 ∨ v 35 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b85 : ¬ v 85 := u5x0 h.g17.c3333 b29 b56 b63 b35
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b70 : ¬ v 70 := u5x4 h.g24.c4121 (neg2 b71) b43 b54 b48
  have b68 : v 68 := u5x4 h.g24.c4120 (neg2 b71) b43 b54 b48
  have b89 : ¬ v 89 := u5x0 h.g8.c1009 b5 b56 b63 b70
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  exact u4x4 h.g47.c8323 (neg2 b55) b42 b35 b89

theorem d14139 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 6 ∨ v 55 ∨ v 40 ∨ v 85 ∨ v 91 ∨ v 42 ∨ v 35 ∨ v 29 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u5x0 (d12342 v h) (neg2 b68) b55 b35 b48
  have b84 : v 84 := u4x2 h.g31.c5077 (neg2 b68) b29 b91
  have b78 : ¬ v 78 := u4x2 h.g31.c5080 (neg2 b68) b29 b91
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b30 : ¬ v 30 := u4x0 h.g3.c388 (neg2 b37) (neg2 b34) (neg2 b41)
  exact u4x4 h.g31.c5158 b2 b30 b78 b85

theorem d14140 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b63 : ¬ v 63 := u9x0 (d14137 v h) b42 (neg2 b49) b35 b56 b29 (neg2 b33) b48 b5
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b85 : ¬ v 85 := u5x0 h.g17.c3333 b29 b56 b63 b35
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b40 : ¬ v 40 := u9x0 (d14138 v h) b63 b42 b35 b56 b29 (neg2 b33) b48 b5
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b6 : v 6 := u11x0 (d14133 v h) b55 b54 b40 b42 (neg2 b49) b35 b56 b29 b48 b5
  have b68 : ¬ v 68 := u10x0 (d14139 v h) (neg2 b6) b55 b40 b85 b91 b42 b35 b29 b48
  have b57 : ¬ v 57 := u4x0 (d11634 v h) (neg2 b71) b68 b5
  have b61 : v 61 := u4x2 (d11612 v h) (neg2 b71) b68 b54
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b34 : v 34 := u5x3 (d14104 v h) b35 (neg2 b61) b56 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3309 b35 b55 (neg2 b61)
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b38 : ¬ v 38 := u11x0 (d14128 v h) (neg2 b6) b85 (neg2 b61) b64 b57 (neg2 b71) b42 (neg2 b49) b35 b56
  have b62 : ¬ v 62 := u4x2 h.g20.c3597 b38 b40 b42
  have b3 : v 3 := u5x1 h.g33.c5875 (neg2 b50) b75 b38 b89
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b31 : ¬ v 31 := u4x1 h.g0.c77 (neg2 b3) (neg2 b6) (neg2 b34)
  exact u4x4 h.g34.c6406 (neg2 b69) b38 b31 b91

theorem d14141 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 84 ∨ v 76 ∨ ¬ v 34 ∨ v 78 ∨ v 40 ∨ ¬ v 42 ∨ v 35 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b89 : ¬ v 89 := u4x0 h.g8.c1033 b5 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b85 : ¬ v 85 := u4x2 (d11663 v h) b6 b5 b70
  have b62 : ¬ v 62 := u5x0 h.g40.c7330 b40 b76 (neg2 b82) b90
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b55 : v 55 := u4x2 h.g17.c3306 (neg2 b84) b35 b62
  have b39 : v 39 := u4x1 h.g36.c6658 (neg2 b55) b75 b89
  have b4 : ¬ v 4 := u4x0 h.g0.c102 (neg2 b39) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d14142 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b42 : v 42 := u8x0 (d14140 v h) (neg2 b49) b35 b56 b29 (neg2 b33) b48 b5
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b43 : ¬ v 43 := u3x1 (d13242 v h) (neg2 b49) (neg2 b42)
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b84 : v 84 := u5x3 h.g31.c5070 (neg2 b68) b29 (neg2 b71) b43
  have b70 : v 70 := u9x0 (d14141 v h) (neg2 b84) b76 (neg2 b34) b78 b40 (neg2 b42) b35 b5
  have b54 : v 54 := u5x2 h.g24.c4121 (neg2 b71) b43 b48 (neg2 b70)
  have b62 : v 62 := u4x3 h.g17.c3315 (neg2 b84) b35 (neg2 b54)
  have b89 : v 89 := u4x3 h.g47.c8293 (neg2 b54) b35 (neg2 b84)
  exact u5x5 h.g22.c3929 (neg2 b89) b40 b56 (neg2 b62) (neg2 b69)

theorem d14143 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 75 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 84 ∨ v 6 ∨ v 49 ∨ v 56 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b90 : v 90 := u5x4 h.g39.c7195 (neg2 b57) b5 b76 (neg2 b82)
  have b89 : ¬ v 89 := u5x4 h.g39.c7196 (neg2 b57) b5 b76 (neg2 b82)
  have b38 : v 38 := u4x1 h.g33.c6010 (neg2 b55) b75 b89
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  exact u4x4 h.g34.c6429 (neg2 b70) b45 b31 b84

theorem d14144 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 40 ∨ v 6 ∨ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b34 : v 34 := u4x2 h.g15.c3051 b29 (neg2 b54) b35
  have b61 : ¬ v 61 := u4x2 h.g15.c3046 b29 (neg2 b54) b64
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b43 : v 43 := u6x4 (d13882 v h) b29 b84 b35 (neg2 b54) b5
  have b75 : ¬ v 75 := u4x0 h.g21.c3755 b40 b61 (neg2 b69)
  have b83 : ¬ v 83 := u11x0 (d14143 v h) b75 (neg2 b43) (neg2 b57) (neg2 b34) b84 b6 b49 b56 b48 b5
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b85 : ¬ v 85 := u4x2 (d11623 v h) b83 (neg2 b57) b29
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  exact u4x4 (d11668 v h) (neg2 b71) b68 b6 b5

theorem d14145 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 6 ∨ v 49 ∨ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b54 : ¬ v 54 := u9x0 (d14144 v h) b40 b6 b49 b35 b56 b29 b48 b5
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b91 : v 91 := u5x4 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82)
  have b61 : ¬ v 61 := u4x3 h.g19.c3498 (neg2 b91) b35 b56
  have b63 : v 63 := u4x3 h.g18.c3495 (neg2 b91) b35 b56
  have b75 : ¬ v 75 := u4x0 h.g21.c3755 b40 b61 (neg2 b69)
  have b84 : ¬ v 84 := u5x3 h.g49.c8519 (neg2 b63) b49 b76 (neg2 b91)
  have b83 : v 83 := u5x3 h.g49.c8534 (neg2 b63) b49 b35 (neg2 b91)
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b50 : ¬ v 50 := u5x0 h.g43.c7683 b6 b75 (neg2 b83) b48
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b57 : v 57 := u4x2 h.g15.c3034 b29 b50 b64
  exact u5x5 h.g39.c7198 (neg2 b57) b5 b76 b40 b90

theorem d14146 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 35 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u7x0 (d14142 v h) b35 b56 b29 (neg2 b33) b48 b5
  have b40 : v 40 := u8x0 (d14145 v h) b6 b49 b35 b56 b29 b48 b5
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  exact u4x4 h.g42.c7590 b6 b34 b78 b48

theorem d14147 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b49 : ¬ v 49 := u7x0 (d14142 v h) b35 b56 b29 (neg2 b33) b48 b5
  have b6 : v 6 := u7x0 (d14146 v h) b35 b56 b29 (neg2 b33) b48 b5
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b40 : ¬ v 40 := u9x0 (d14138 v h) b63 b42 b35 b56 b29 (neg2 b33) b48 b5
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  exact u5x5 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82) b91

theorem d14148 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 40 ∨ v 42 ∨ v 49 ∨ v 56 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b62 : ¬ v 62 := u4x0 h.g48.c8496 b42 b76 b49
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  exact u5x5 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82) b91

theorem d14149 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 40 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : v 62 := u4x2 h.g6.c839 (neg2 b82) b5 (neg2 b64)
  have b91 : ¬ v 91 := u4x0 h.g22.c4002 b42 b40 (neg2 b62)
  have b77 : ¬ v 77 := u4x0 h.g21.c3813 b42 b40 (neg2 b62)
  exact u5x5 h.g40.c7384 (neg2 b64) b5 b77 (neg2 b82) b91

theorem d14150 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 42 ∨ v 49 ∨ ¬ v 35 ∨ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b54 : v 54 := u7x0 (d14148 v h) b40 b42 b49 b56 b48 b5
  have b64 : ¬ v 64 := u4x0 (d14149 v h) b40 b42 b5
  have b61 : ¬ v 61 := u4x2 h.g15.c3046 b29 (neg2 b54) b64
  have b57 : v 57 := u4x2 h.g15.c3043 b29 (neg2 b54) b64
  have b34 : v 34 := u4x2 h.g15.c3049 b29 (neg2 b54) b64
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b69 : v 69 := u4x3 h.g6.c841 (neg2 b82) b5 (neg2 b57)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b55 : ¬ v 55 := u4x0 h.g47.c8307 b42 b75 b49
  have b91 : v 91 := u5x4 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82)
  have b78 : ¬ v 78 := u9x0 (d14079 v h) b75 b77 b42 (neg2 b57) b29 b40 b6 b5
  have b83 : ¬ v 83 := u4x0 h.g26.c4446 b48 b55 b49
  have b63 : v 63 := u5x3 h.g22.c3998 (neg2 b91) b42 b40 (neg2 b69)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  exact u5x5 h.g49.c8516 (neg2 b63) b49 b76 b83 (neg2 b91)

theorem d14151 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 42 ∨ v 49 ∨ v 56 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : v 62 := u4x2 h.g6.c839 (neg2 b82) b5 (neg2 b64)
  have b77 : ¬ v 77 := u4x2 h.g48.c8505 (neg2 b62) b42 b49
  have b91 : ¬ v 91 := u4x0 h.g22.c3984 b42 b56 (neg2 b62)
  exact u5x5 h.g40.c7384 (neg2 b64) b5 b77 (neg2 b82) b91

theorem d14152 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b35 : v 35 := u6x0 (d14147 v h) b56 b29 (neg2 b33) b48 b5
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b40 : v 40 := u8x0 (d14150 v h) b42 b49 (neg2 b35) b56 b29 b48 b5
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b64 : ¬ v 64 := u5x0 (d14151 v h) b42 b49 b56 b5
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b71 : ¬ v 71 := u5x0 h.g24.c4122 b43 b54 b48 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b70 : v 70 := u5x4 h.g17.c3337 (neg2 b85) b29 b56 b34
  have b68 : ¬ v 68 := u5x4 h.g17.c3332 (neg2 b85) b29 b56 b63
  have b84 : v 84 := u5x3 h.g31.c5132 (neg2 b70) b43 b29 (neg2 b85)
  have b83 : ¬ v 83 := u5x3 h.g45.c8050 (neg2 b70) b48 b34 b91
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b61 : ¬ v 61 := u4x0 h.g29.c4890 b29 b83 b43
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  exact u5x5 h.g5.c640 (neg2 b75) b5 (neg2 b50) b61 b68

theorem d14153 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b35 : v 35 := u6x0 (d14147 v h) b56 b29 (neg2 b33) b48 b5
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b42 : v 42 := u6x0 (d14152 v h) b56 b29 (neg2 b33) b48 b5
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b34 : ¬ v 34 := u4x0 h.g3.c399 (neg2 b41) (neg2 b35) (neg2 b42)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b89 : v 89 := u4x0 (d11537 v h) (neg2 b78) b29 (neg2 b50)
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  exact u4x4 h.g41.c7523 (neg2 b69) b40 b77 (neg2 b89)

theorem d14154 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 56 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b40 : ¬ v 40 := u5x2 (d12881 v h) (neg2 b47) (neg2 b56) b48 (neg2 b42)
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b43 : v 43 := u4x0 h.g23.c4021 (neg2 b56) b48 b64
  have b49 : ¬ v 49 := u3x0 (d13242 v h) (neg2 b43) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g26.c4482 b49 (neg2 b56) b48
  have b77 : ¬ v 77 := u4x0 h.g25.c4293 b49 (neg2 b56) b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4266 b48 (neg2 b56) b49
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4455 b48 (neg2 b56) b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b90 : ¬ v 90 := u4x0 h.g8.c1060 b6 b5 b70
  have b85 : ¬ v 85 := u4x2 (d11663 v h) b6 b5 b70
  have b60 : v 60 := u4x2 h.g20.c3620 b39 b40 (neg2 b69)
  have b4 : v 4 := u4x0 h.g35.c6460 b32 b39 b85
  have b25 : v 25 := u5x1 h.g36.c6805 (neg2 b60) b32 b83 b90
  have b28 : v 28 := u5x1 h.g48.c8434 (neg2 b60) b76 b83 b90
  exact u4x4 h.g0.c60 (neg2 b4) (neg2 b25) (neg2 b7) (neg2 b28)

theorem d14155 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 42 ∨ ¬ v 56 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b84 : ¬ v 84 := u4x0 h.g26.c4482 b49 (neg2 b56) b48
  have b77 : ¬ v 77 := u4x0 h.g25.c4293 b49 (neg2 b56) b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4266 b48 (neg2 b56) b49
  have b75 : v 75 := u4x2 h.g47.c8334 (neg2 b56) b49 b42
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b63 : ¬ v 63 := u4x0 h.g49.c8523 b49 b76 b42
  have b85 : v 85 := u4x3 h.g38.c7096 b5 (neg2 b75) (neg2 b82)
  exact u4x4 (d11554 v h) b63 b5 b70 (neg2 b85)

theorem d14156 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 70 ∨ v 76 ∨ v 77 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b6 : v 6 := u4x0 (d11663 v h) b5 (neg2 b85) b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b91 : ¬ v 91 := u7x0 (d14134 v h) (neg2 b6) b40 b42 (neg2 b49) b35 b5
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4453 b48 (neg2 b56) b69
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b44 : v 44 := u4x1 h.g32.c5574 (neg2 b63) b76 b83
  exact u3x3 (d13259 v h) (neg2 b44) (neg2 b37) (neg2 b43)

theorem d14157 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 76 ∨ v 77 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b85 : ¬ v 85 := u10x0 (d14156 v h) b70 b76 b77 (neg2 b43) b35 b42 (neg2 b56) b48 b5
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b63 : ¬ v 63 := u6x3 (d14084 v h) b83 b76 (neg2 b49) b85 (neg2 b43)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b61 : v 61 := u4x2 (d11617 v h) (neg2 b71) b68 b5
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b38 : v 38 := u4x0 h.g20.c3597 b40 (neg2 b62) b42
  have b78 : ¬ v 78 := u5x0 h.g16.c3147 b29 b55 (neg2 b61) b35
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b30 : v 30 := u4x1 h.g31.c5158 b2 b78 b85
  have b31 : v 31 := u4x1 h.g33.c5806 b3 b78 b85
  exact u4x4 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b31) (neg2 b38)

theorem d14158 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 76 ∨ v 77 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b84 : v 84 := u10x0 (d14157 v h) b76 b77 (neg2 b43) b35 b42 (neg2 b56) b29 b48 b5
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b75 : ¬ v 75 := u4x1 h.g38.c7096 b5 (neg2 b82) b85
  have b71 : v 71 := u4x1 h.g38.c7087 b5 (neg2 b82) b85
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b63 : ¬ v 63 := u6x3 (d14084 v h) b83 b76 (neg2 b49) b85 (neg2 b43)
  have b91 : ¬ v 91 := u5x4 (d8664 v h) b42 b35 b83 (neg2 b84)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b54 : ¬ v 54 := u4x0 h.g47.c8293 b35 (neg2 b84) b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b68 : ¬ v 68 := u10x0 (d14139 v h) (neg2 b6) b55 b40 b85 b91 b42 b35 b29 b48
  exact u4x4 (d11612 v h) (neg2 b71) b68 b61 b54

theorem d14159 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 77 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b84 : v 84 := u10x0 (d14157 v h) b76 b77 (neg2 b43) b35 b42 (neg2 b56) b29 b48 b5
  have b85 : v 85 := u10x0 (d14158 v h) b76 b77 (neg2 b43) b35 b42 (neg2 b56) b29 b48 b5
  have b70 : v 70 := u10x1 (d14156 v h) (neg2 b85) b76 b77 (neg2 b43) b35 b42 (neg2 b56) b48 b5
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b44 : v 44 := u4x0 h.g23.c4049 (neg2 b56) b48 (neg2 b70)
  have b91 : ¬ v 91 := u5x4 (d8664 v h) b42 b35 b83 (neg2 b84)
  have b37 : ¬ v 37 := u3x1 (d13259 v h) (neg2 b44) (neg2 b43)
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b62 : ¬ v 62 := u4x2 h.g19.c3570 b37 b40 b42
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d14160 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 68 ∨ v 77 ∨ ¬ v 43 ∨ v 42 ∨ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b78 : ¬ v 78 := u4x2 h.g31.c5080 (neg2 b68) b29 b91
  have b6 : v 6 := u4x2 h.g6.c844 (neg2 b82) b5 b69
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b37 : v 37 := u4x0 h.g19.c3570 b40 (neg2 b62) b42
  have b38 : v 38 := u4x0 h.g20.c3597 b40 (neg2 b62) b42
  have b2 : ¬ v 2 := u4x0 h.g0.c94 (neg2 b37) (neg2 b6) (neg2 b41)
  have b44 : ¬ v 44 := u3x0 (d13259 v h) (neg2 b37) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g0.c98 (neg2 b38) (neg2 b6) (neg2 b41)
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  have b30 : v 30 := u4x1 h.g31.c5160 b2 b78 b44
  have b31 : v 31 := u4x1 h.g33.c5808 b3 b78 b45
  exact u4x4 h.g3.c385 (neg2 b30) (neg2 b37) (neg2 b31) (neg2 b38)

theorem d14161 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 43 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b76 : v 76 := u9x0 (d14159 v h) b77 (neg2 b43) b35 b42 (neg2 b56) b29 b48 b5
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b91 : v 91 := u7x0 (d14160 v h) (neg2 b68) b77 (neg2 b43) b42 b29 b5
  have b55 : ¬ v 55 := u4x0 h.g47.c8324 b42 b35 (neg2 b91)
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b6 : ¬ v 6 := u7x1 (d14134 v h) (neg2 b91) b40 b42 (neg2 b49) b35 b5
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  exact u4x4 h.g42.c7581 b6 (neg2 b76) b78 b48

theorem d14162 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 64 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : v 43 := u4x0 h.g23.c4021 (neg2 b56) b48 b64
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b77 : v 77 := u8x0 (d14161 v h) (neg2 b43) b35 b42 (neg2 b56) b29 b48 b5
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b75 : ¬ v 75 := u5x2 h.g41.c7528 (neg2 b69) b40 (neg2 b82) b91
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b70 : ¬ v 70 := u4x3 h.g25.c4265 (neg2 b76) b48 (neg2 b56)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b6 : v 6 := u4x1 h.g8.c1060 (neg2 b90) b5 b70
  have b55 : v 55 := u10x2 (d14139 v h) (neg2 b68) (neg2 b6) b40 b85 b91 b42 b35 b29 b48
  have b89 : v 89 := u4x3 h.g47.c8305 (neg2 b55) b42 b75
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b19 : v 19 := u6x0 (d13531 v h) b64 b57 (neg2 b89) (neg2 b41) b70
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b14 : v 14 := u6x0 (d12442 v h) b21 (neg2 b77) (neg2 b82) b54 b62
  have b12 : ¬ v 12 := u4x0 h.g2.c230 (neg2 b47) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  exact u4x4 h.g10.c1681 (neg2 b89) b12 b13 b70

theorem d14163 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 35 ∨ v 42 ∨ ¬ v 56 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b43 : v 43 := u4x0 h.g23.c4021 (neg2 b56) b48 b64
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b77 : v 77 := u8x0 (d14161 v h) (neg2 b43) b35 b42 (neg2 b56) b29 b48 b5
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b62 : ¬ v 62 := u4x3 h.g21.c3813 (neg2 b77) b42 b40
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b75 : ¬ v 75 := u5x2 h.g41.c7528 (neg2 b69) b40 (neg2 b82) b91
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b76 : ¬ v 76 := u8x0 (d14162 v h) b64 b35 b42 (neg2 b56) b29 b48 b5
  have b63 : ¬ v 63 := u6x3 (d14084 v h) b83 b76 (neg2 b49) b85 (neg2 b43)
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b67 : ¬ v 67 := u9x0 (d13547 v h) (neg2 b43) b84 (neg2 b49) (neg2 b77) b54 b91 b29 (neg2 b41)
  have b46 : v 46 := u4x0 h.g23.c4102 (neg2 b56) b48 b67
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  exact u5x5 h.g35.c6523 (neg2 b50) b4 b75 b39 b89

theorem d14164 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b56 : v 56 := u5x0 (d14153 v h) b29 (neg2 b33) b48 b5
  have b42 : ¬ v 42 := u5x0 (d14154 v h) (neg2 b56) (neg2 b33) b48 b5
  have b49 : v 49 := u5x0 (d14155 v h) b42 (neg2 b56) b48 b5
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b64 : v 64 := u7x0 (d14163 v h) b35 b42 (neg2 b56) b29 b48 b5
  have b62 : v 62 := u4x2 h.g6.c839 (neg2 b82) b5 (neg2 b64)
  have b57 : ¬ v 57 := u4x2 h.g6.c842 (neg2 b82) b5 (neg2 b64)
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b77 : v 77 := u5x2 h.g40.c7384 (neg2 b64) b5 (neg2 b82) b91
  exact u4x4 h.g21.c3795 (neg2 b77) b42 b54 (neg2 b62)

theorem d14165 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 42 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : v 29 := u4x0 (d14164 v h) (neg2 b33) b48 b5
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b64 : ¬ v 64 := u4x0 (d14149 v h) b40 b42 b5
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b35 : v 35 := u5x0 (d14104 v h) (neg2 b61) b56 b34 b42
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b54 : v 54 := u7x0 (d14148 v h) b40 b42 b49 b56 b48 b5
  have b57 : v 57 := u7x4 (d12543 v h) (neg2 b77) b49 (neg2 b29) b64 (neg2 b35) b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8316 b42 (neg2 b77) b49
  have b21 : v 21 := u4x0 h.g46.c8127 (neg2 b77) b42 b49
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b19 : ¬ v 19 := u4x0 h.g2.c272 (neg2 b33) (neg2 b21) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b71 : ¬ v 71 := u4x2 (d11632 v h) b83 (neg2 b57) b43
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b85 : ¬ v 85 := u5x0 h.g11.c2215 b15 b19 b63 b70
  exact u4x4 h.g38.c7087 b5 b71 (neg2 b82) b85

theorem d14166 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b29 : v 29 := u4x0 (d14164 v h) (neg2 b33) b48 b5
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b64 : ¬ v 64 := u4x0 (d14149 v h) b40 b42 b5
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b77 : ¬ v 77 := u5x0 (d14165 v h) b42 (neg2 b33) b48 b5
  have b91 : v 91 := u5x4 h.g41.c7519 (neg2 b69) b40 b77 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g41.c7523 (neg2 b69) b40 b77
  have b63 : v 63 := u4x3 h.g22.c3999 (neg2 b91) b42 b40
  have b35 : v 35 := u4x1 h.g19.c3501 (neg2 b91) b56 b34
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b54 : v 54 := u7x0 (d14148 v h) b40 b42 b49 b56 b48 b5
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b83 : ¬ v 83 := u4x2 h.g43.c7809 (neg2 b54) b34 b48
  have b71 : ¬ v 71 := u4x2 h.g30.c4935 (neg2 b63) b43 b83
  have b32 : ¬ v 32 := u7x0 (d13393 v h) (neg2 b35) (neg2 b7) (neg2 b33) b71 (neg2 b29) (neg2 b47)
  have b81 : ¬ v 81 := u4x2 h.g36.c6646 (neg2 b54) b32 b89
  have b68 : ¬ v 68 := u4x3 h.g16.c3131 b32 (neg2 b54) b34
  have b67 : v 67 := u4x3 h.g16.c3130 b32 (neg2 b54) b34
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  have b6 : v 6 := u4x1 h.g5.c682 (neg2 b76) b5 b68
  have b26 : v 26 := u4x1 h.g14.c2783 (neg2 b82) b62 (neg2 b67)
  have b22 : ¬ v 22 := u3x0 (d13235 v h) (neg2 b27) (neg2 b41)
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b84 : v 84 := u5x3 h.g30.c5034 (neg2 b67) b22 b77 b43
  have b55 : v 55 := u4x2 h.g14.c2820 (neg2 b84) b28 b62
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b19 : v 19 := u7x0 (d12479 v h) (neg2 b6) (neg2 b82) (neg2 b7) (neg2 b75) b68 b62
  have b21 : ¬ v 21 := u4x2 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b20 : ¬ v 20 := u4x2 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  exact u4x4 h.g12.c2367 (neg2 b91) b21 b56 b20

theorem d14167 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b29 : v 29 := u4x0 (d14164 v h) (neg2 b33) b48 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b42 : v 42 := u4x0 (d14166 v h) (neg2 b33) b48 b5
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b56 : ¬ v 56 := u5x1 (d14154 v h) (neg2 b42) (neg2 b33) b48 b5
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b75 : v 75 := u4x1 (d11720 v h) (neg2 b50) (neg2 b78) b43
  exact u5x5 h.g41.c7528 (neg2 b69) b40 (neg2 b75) (neg2 b82) b91

theorem d14168 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 42 ∨ v 33 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  exact u4x4 h.g17.c3276 (neg2 b82) b33 b34 b35

theorem d14169 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u3x0 (d14072 v h) b6 b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b29 : ¬ v 29 := u4x0 (d14168 v h) (neg2 b42) b33 (neg2 b82)
  have b34 : v 34 := u4x2 h.g15.c3058 b29 b33 b64
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b90 : v 90 := u5x4 h.g39.c7213 (neg2 b57) b5 b33 (neg2 b82)
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b78 : ¬ v 78 := u4x1 (d11535 v h) (neg2 b57) b29 (neg2 b85)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b71 : v 71 := u4x1 h.g42.c7571 b6 b78 (neg2 b90)
  have b77 : v 77 := u4x2 h.g45.c8034 (neg2 b70) b48 (neg2 b83)
  have b55 : v 55 := u4x2 h.g26.c4445 (neg2 b83) b48 (neg2 b70)
  have b38 : v 38 := u4x0 h.g19.c3587 (neg2 b55) (neg2 b62) (neg2 b69)
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b84 : v 84 := u4x2 h.g31.c5078 (neg2 b68) b29 (neg2 b85)
  have b45 : v 45 := u4x3 h.g33.c5808 b3 b31 b78
  have b49 : v 49 := u5x1 (d10313 v h) (neg2 b84) (neg2 b77) b35 (neg2 b70)
  exact u4x4 h.g4.c435 (neg2 b38) (neg2 b45) (neg2 b42) (neg2 b49)

theorem d14170 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b83 : v 83 := u4x0 (d11623 v h) (neg2 b57) (neg2 b85) b29
  have b70 : v 70 := u4x3 (d11658 v h) (neg2 b57) b5 (neg2 b85)
  exact u4x4 h.g26.c4445 (neg2 b83) b48 b55 (neg2 b70)

theorem d14171 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 35 ∨ v 29 ∨ v 33 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b6 : v 6 := u4x0 (d11663 v h) b5 (neg2 b85) b70
  have b34 : v 34 := u5x3 h.g18.c3355 (neg2 b85) b29 b33 b70
  exact u4x4 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7) (neg2 b35)

theorem d14172 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b57 : ¬ v 57 := u4x1 (d11623 v h) b83 (neg2 b85) b29
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b40 : v 40 := u4x1 (d14149 v h) (neg2 b64) b42 b5
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  exact u4x4 h.g30.c4944 (neg2 b63) b43 b29 b83

theorem d14173 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b35 : v 35 := u4x0 (d14170 v h) b29 b48 b5
  have b70 : v 70 := u5x0 (d14171 v h) (neg2 b35) b29 b33 b5
  have b83 : v 83 := u4x0 (d14172 v h) b29 b48 b5
  have b77 : v 77 := u4x2 h.g45.c8034 (neg2 b70) b48 (neg2 b83)
  have b55 : v 55 := u4x2 h.g26.c4445 (neg2 b83) b48 (neg2 b70)
  exact u4x4 h.g47.c8314 (neg2 b55) b42 (neg2 b77) b89

theorem d14174 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 55 ∨ ¬ v 69 ∨ ¬ v 29 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b38 : ¬ v 38 := u6x1 (d12835 v h) (neg2 b55) (neg2 b41) (neg2 b62) b42 (neg2 b29)
  exact u4x4 h.g19.c3587 b38 (neg2 b55) (neg2 b62) (neg2 b69)

theorem d14175 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 12 ∨ ¬ v 13 ∨ v 56 ∨ v 62 ∨ ¬ v 90 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b26 : v 26 := u4x1 h.g14.c2783 (neg2 b82) b62 (neg2 b67)
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  exact u4x4 h.g1.c166 (neg2 b12) (neg2 b26) (neg2 b13) (neg2 b27)

theorem d14176 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 64 ∨ ¬ v 70 ∨ ¬ v 90 ∨ ¬ v 6 ∨ v 57 ∨ ¬ v 55 ∨ v 68 ∨ ¬ v 69 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 85 ∨ v 89 ∨ v 48 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b62 : ¬ v 62 := u5x0 (d14174 v h) (neg2 b55) (neg2 b69) (neg2 b29) b42
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b73 : ¬ v 73 := u4x2 h.g33.c6019 (neg2 b55) b38 b89
  have b59 : v 59 := u4x2 h.g19.c3584 b38 (neg2 b55) (neg2 b69)
  have b91 : v 91 := u4x3 h.g34.c6388 (neg2 b69) b38 b77
  have b45 : v 45 := u4x1 h.g34.c6417 (neg2 b70) b77 b38
  have b31 : v 31 := u4x2 h.g33.c6028 (neg2 b55) b38 b89
  have b21 : v 21 := u4x0 h.g46.c8114 b73 (neg2 b84) (neg2 b91)
  have b63 : v 63 := u4x3 h.g22.c3990 (neg2 b91) b42 (neg2 b55)
  have b49 : ¬ v 49 := u4x3 h.g3.c414 (neg2 b31) (neg2 b45) (neg2 b35)
  have b43 : ¬ v 43 := u4x1 h.g3.c401 (neg2 b29) (neg2 b31) (neg2 b45)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b76 : v 76 := u4x2 h.g30.c4926 (neg2 b63) b43 b83
  have b71 : ¬ v 71 := u4x2 h.g30.c4935 (neg2 b63) b43 b83
  have b56 : ¬ v 56 := u5x2 h.g26.c4478 (neg2 b84) b49 (neg2 b63) (neg2 b70)
  have b54 : v 54 := u5x2 h.g25.c4254 (neg2 b76) b48 (neg2 b63) b49
  have b78 : ¬ v 78 := u8x0 (d14098 v h) b62 (neg2 b29) b57 b49 (neg2 b70) b43 b42
  have b52 : ¬ v 52 := u4x1 h.g10.c1753 b15 b20 b64
  have b66 : ¬ v 66 := u5x4 h.g11.c2201 (neg2 b85) b15 b56 (neg2 b59)
  have b13 : v 13 := u7x0 (d13022 v h) b66 b52 (neg2 b45) (neg2 b76) b68 (neg2 b47)
  have b8 : ¬ v 8 := u3x0 (d13253 v h) (neg2 b13) (neg2 b41)
  have b12 : v 12 := u4x1 h.g8.c1108 b8 b57 b64
  have b67 : ¬ v 67 := u7x0 (d14175 v h) (neg2 b12) (neg2 b13) b56 b62 (neg2 b90) (neg2 b82)
  have b32 : v 32 := u4x0 h.g16.c3130 (neg2 b54) b34 b67
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x3 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32)
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d14177 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 20 ∨ v 56 ∨ ¬ v 19 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : ¬ v 14 := u4x2 h.g1.c167 (neg2 b12) (neg2 b26) (neg2 b28)
  have b13 : ¬ v 13 := u4x2 h.g1.c145 (neg2 b12) (neg2 b19) (neg2 b20)
  exact u4x4 h.g10.c1692 (neg2 b90) b13 b56 b14

theorem d14178 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 64 ∨ v 62 ∨ v 57 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u4x3 h.g9.c1488 (neg2 b82) b12 b62
  have b8 : v 8 := u4x0 h.g8.c1108 b12 b57 b64
  exact u4x4 h.g1.c174 (neg2 b8) (neg2 b29) (neg2 b14) (neg2 b35)

theorem d14179 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 91 ∨ v 56 ∨ ¬ v 19 ∨ ¬ v 90 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20)
  have b28 : ¬ v 28 := u7x2 (d14177 v h) (neg2 b12) (neg2 b26) (neg2 b20) b56 (neg2 b19) (neg2 b90)
  exact u4x4 h.g15.c3015 (neg2 b91) b28 b56 b27

theorem d14180 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b29 : v 29 := u3x0 (d14173 v h) b48 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b68 : ¬ v 68 := u4x3 h.g17.c3275 (neg2 b82) b33 b34
  have b69 : v 69 := u4x3 h.g17.c3274 (neg2 b82) b33 b34
  have b35 : v 35 := u4x3 h.g17.c3276 (neg2 b82) b33 b34
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b57 : ¬ v 57 := u4x2 h.g5.c652 (neg2 b75) b5 b68
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  have b90 : v 90 := u4x3 h.g40.c7321 (neg2 b61) b33 (neg2 b82)
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b83 : ¬ v 83 := u5x3 h.g45.c8051 (neg2 b70) b48 b34 (neg2 b90)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b62 : ¬ v 62 := u5x0 (d14174 v h) (neg2 b55) (neg2 b69) (neg2 b29) b42
  have b64 : ¬ v 64 := u4x3 h.g6.c839 (neg2 b82) b5 b62
  have b19 : v 19 := u7x0 (d12479 v h) (neg2 b6) (neg2 b82) (neg2 b7) (neg2 b75) b68 b62
  have b38 : v 38 := u16x0 (d14176 v h) b64 (neg2 b70) (neg2 b90) (neg2 b6) b57 (neg2 b55) b68 (neg2 b69) (neg2 b35) (neg2 b29) b42 (neg2 b85) b89 b48 (neg2 b82)
  have b31 : ¬ v 31 := u3x0 (d13245 v h) (neg2 b38) (neg2 b29)
  have b66 : v 66 := u4x3 h.g15.c3109 b31 b33 (neg2 b61)
  have b45 : v 45 := u4x3 h.g34.c6186 (neg2 b61) b31 b83
  have b43 : ¬ v 43 := u3x2 (d13248 v h) (neg2 b45) (neg2 b38)
  have b40 : ¬ v 40 := u4x2 h.g4.c433 (neg2 b38) (neg2 b45) (neg2 b47)
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b91 : v 91 := u5x4 h.g41.c7537 (neg2 b69) b40 b33 (neg2 b82)
  have b20 : v 20 := u4x1 h.g12.c2339 (neg2 b90) b56 (neg2 b66)
  have b12 : v 12 := u7x0 (d14178 v h) b64 b62 b57 (neg2 b35) (neg2 b29) (neg2 b82)
  have b26 : ¬ v 26 := u7x0 (d14179 v h) (neg2 b12) (neg2 b20) (neg2 b91) b56 (neg2 b19) (neg2 b90)
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b22 : v 22 := u4x0 h.g12.c2404 b26 b57 b64
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d14181 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 62 ∨ v 64 ∨ v 55 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b28 : v 28 := u4x1 h.g14.c2820 (neg2 b84) b55 b62
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b78 : ¬ v 78 := u5x0 h.g25.c4310 b43 b55 b48 (neg2 b70)
  have b27 : v 27 := u4x2 h.g12.c2410 b22 b26 b64
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d14182 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 57 ∨ v 62 ∨ v 64 ∨ ¬ v 35 ∨ ¬ v 29 ∨ ¬ v 82 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b22 : v 22 := u4x0 h.g12.c2404 b26 b57 b64
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d14183 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 26 ∨ v 75 ∨ ¬ v 6 ∨ v 70 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u4x3 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b56 : ¬ v 56 := u4x0 h.g47.c8334 b49 b75 b42
  exact u5x5 h.g14.c2851 (neg2 b85) b22 b56 b27 b70

theorem d14184 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 22 ∨ v 84 ∨ v 28 ∨ v 75 ∨ v 64 ∨ ¬ v 29 ∨ ¬ v 85 ∨ v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b67 : ¬ v 67 := u5x0 h.g45.c7968 b27 b34 b84 b48
  have b56 : v 56 := u5x2 h.g14.c2853 (neg2 b85) b22 b27 b28
  have b32 : v 32 := u4x0 h.g16.c3139 b33 b34 b67
  have b43 : v 43 := u4x0 h.g23.c4021 (neg2 b56) b48 b64
  exact u5x5 (d13572 v h) (neg2 b32) (neg2 b43) b75 (neg2 b56) (neg2 b29)

theorem d14185 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 84 ∨ v 28 ∨ ¬ v 26 ∨ v 75 ∨ v 71 ∨ v 61 ∨ v 90 ∨ v 57 ∨ v 64 ∨ ¬ v 35 ∨ ¬ v 29 ∨ v 42 ∨ ¬ v 85 ∨ v 89 ∨ v 33 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b50 : v 50 := u4x1 h.g12.c2386 b22 b57 b64
  have b27 : v 27 := u10x0 (d14184 v h) b22 b84 b28 b75 b64 (neg2 b29) (neg2 b85) b33 b48
  have b40 : ¬ v 40 := u4x1 h.g3.c355 (neg2 b26) (neg2 b27) (neg2 b41)
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b32 : ¬ v 32 := u11x0 (d13376 v h) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b90 b42 (neg2 b29)
  have b67 : ¬ v 67 := u5x0 h.g30.c5033 b22 b77 b84 (neg2 b85)
  exact u4x4 h.g16.c3139 b32 b33 b34 b67

theorem d14186 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 64 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b55 : ¬ v 55 := u3x0 (d14180 v h) b48 b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b29 : v 29 := u3x0 (d14173 v h) b48 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b68 : ¬ v 68 := u4x3 h.g17.c3275 (neg2 b82) b33 b34
  have b35 : v 35 := u4x3 h.g17.c3276 (neg2 b82) b33 b34
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b70 : ¬ v 70 := u7x0 (d14181 v h) b62 b64 b55 (neg2 b35) (neg2 b29) b48
  have b57 : ¬ v 57 := u4x0 (d11658 v h) b5 (neg2 b85) b70
  have b6 : v 6 := u4x0 (d11663 v h) b5 (neg2 b85) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7321 b33 (neg2 b82) b90
  have b71 : ¬ v 71 := u4x0 (d11617 v h) b68 b61 b5
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b26 : v 26 := u7x0 (d14182 v h) b57 b62 b64 (neg2 b35) (neg2 b29) (neg2 b82)
  have b28 : ¬ v 28 := u9x0 (d14183 v h) (neg2 b26) b75 (neg2 b6) b70 (neg2 b35) (neg2 b29) b42 (neg2 b85)
  have b84 : ¬ v 84 := u4x0 h.g14.c2820 b28 b55 b62
  have b22 : v 22 := u17x0 (d14185 v h) b84 b28 (neg2 b26) b75 b71 b61 b90 b57 b64 (neg2 b35) (neg2 b29) b42 (neg2 b85) b89 b33 b48
  have b27 : ¬ v 27 := u3x1 (d13235 v h) (neg2 b22) (neg2 b41)
  have b43 : ¬ v 43 := u4x1 h.g3.c361 (neg2 b22) (neg2 b26) (neg2 b47)
  have b40 : ¬ v 40 := u3x2 (d13250 v h) (neg2 b26) (neg2 b22)
  have b67 : ¬ v 67 := u5x0 h.g45.c7968 b27 b34 b84 b48
  have b50 : v 50 := u4x1 h.g23.c4012 b43 b48 b64
  have b32 : ¬ v 32 := u11x0 (d13376 v h) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b90 b42 (neg2 b29)
  exact u4x4 h.g16.c3139 b32 b33 b34 b67

theorem d14187 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 40 ∨ ¬ v 62 ∨ v 64 ∨ v 55 ∨ v 34 ∨ v 42 ∨ ¬ v 85 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b27 : ¬ v 27 := u4x2 h.g3.c355 (neg2 b26) (neg2 b40) (neg2 b41)
  have b22 : ¬ v 22 := u3x1 (d13250 v h) (neg2 b26) (neg2 b40)
  have b81 : v 81 := u4x2 h.g43.c7671 b27 b34 b48
  have b53 : ¬ v 53 := u4x1 h.g12.c2401 b22 b27 b64
  have b70 : v 70 := u5x4 h.g14.c2851 (neg2 b85) b22 b56 b27
  have b46 : v 46 := u5x1 h.g26.c4391 (neg2 b81) b55 b48 (neg2 b70)
  have b39 : v 39 := u4x0 h.g20.c3606 b53 (neg2 b62) b42
  exact u4x4 h.g4.c436 (neg2 b39) (neg2 b46) (neg2 b40) (neg2 b47)

theorem d14188 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b55 : ¬ v 55 := u3x0 (d14180 v h) b48 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b29 : v 29 := u3x0 (d14173 v h) b48 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b69 : v 69 := u4x3 h.g17.c3274 (neg2 b82) b33 b34
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b62 : v 62 := u4x0 (d14186 v h) b64 b48 b5
  have b40 : v 40 := u4x0 (d12815 v h) (neg2 b62) b42 (neg2 b29)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  have b91 : ¬ v 91 := u5x0 h.g22.c3983 b42 b56 (neg2 b62) (neg2 b69)
  have b26 : ¬ v 26 := u9x0 (d14187 v h) (neg2 b40) (neg2 b62) b64 b55 b34 b42 (neg2 b85) b48
  have b67 : ¬ v 67 := u5x0 h.g41.c7483 b26 b33 (neg2 b82) b91
  have b88 : v 88 := u4x3 h.g39.c7186 b26 b33 (neg2 b82)
  have b32 : v 32 := u4x0 h.g16.c3139 b33 b34 b67
  have b39 : v 39 := u5x1 h.g22.c3903 (neg2 b88) b56 (neg2 b62) b42
  exact u3x3 (d13230 v h) (neg2 b32) (neg2 b39) (neg2 b29)

theorem d14189 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b33 : ¬ v 33 := u3x0 (d14167 v h) b48 b5
  have b42 : ¬ v 42 := u3x0 (d14169 v h) b48 b5
  have b29 : v 29 := u3x0 (d14173 v h) b48 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b68 : ¬ v 68 := u4x3 h.g17.c3275 (neg2 b82) b33 b34
  have b64 : v 64 := u3x0 (d14188 v h) b48 b5
  have b62 : v 62 := u4x2 h.g6.c839 (neg2 b82) b5 (neg2 b64)
  have b91 : v 91 := u5x4 h.g41.c7402 (neg2 b64) b5 b33 (neg2 b82)
  have b56 : v 56 := u4x2 h.g22.c3984 (neg2 b91) b42 (neg2 b62)
  have b76 : v 76 := u4x2 h.g48.c8495 (neg2 b62) b42 (neg2 b91)
  exact u4x4 h.g25.c4264 (neg2 b76) b48 (neg2 b56) b68

theorem d14190 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b6 : v 6 := u3x1 (d14072 v h) (neg2 b64) b5
  have b42 : v 42 := u4x2 (d14149 v h) (neg2 b64) b40 b5
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d14191 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 33 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 (d14168 v h) (neg2 b42) b33 (neg2 b82)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b34 : v 34 := u4x2 h.g15.c3058 b29 b33 b64
  have b35 : v 35 := u6x4 (d11351 v h) b29 b43 b49 (neg2 b85) (neg2 b70)
  exact u4x4 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35) (neg2 b42)

theorem d14192 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 33 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b42 : ¬ v 42 := u3x0 (d14191 v h) b33 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b34 : v 34 := u4x2 h.g15.c3058 b29 b33 b64
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b69 : v 69 := u4x3 h.g6.c841 (neg2 b82) b5 (neg2 b57)
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b62 : ¬ v 62 := u4x3 h.g22.c4002 (neg2 b91) b42 b40
  have b49 : ¬ v 49 := u6x2 (d10284 v h) (neg2 b34) b62 (neg2 b47) (neg2 b84) (neg2 b48)
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d14193 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 33 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b42 : ¬ v 42 := u3x0 (d14191 v h) b33 b5
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b29 : v 29 := u3x0 (d14192 v h) b33 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b69 : v 69 := u4x3 h.g17.c3274 (neg2 b82) b33 b34
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b63 : v 63 := u5x3 h.g22.c3998 (neg2 b91) b42 b40 (neg2 b69)
  have b56 : ¬ v 56 := u4x1 h.g23.c4019 b43 (neg2 b63) (neg2 b70)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b68 : ¬ v 68 := u4x3 h.g17.c3275 (neg2 b82) b33 b34
  have b35 : v 35 := u4x3 h.g17.c3276 (neg2 b82) b33 b34
  have b85 : v 85 := u4x3 h.g38.c7105 b5 b33 (neg2 b82)
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b76 : v 76 := u5x2 h.g49.c8522 (neg2 b63) b49 b42 (neg2 b91)
  have b77 : ¬ v 77 := u5x2 h.g49.c8531 (neg2 b63) b49 b42 (neg2 b91)
  have b6 : v 6 := u4x1 h.g5.c682 (neg2 b76) b5 b68
  have b78 : ¬ v 78 := u5x3 h.g31.c5117 (neg2 b70) b43 b77 (neg2 b85)
  have b84 : v 84 := u5x3 h.g31.c5114 (neg2 b70) b43 b77 (neg2 b85)
  have b71 : ¬ v 71 := u8x0 (d10553 v h) b40 b43 b34 b77 (neg2 b63) (neg2 b85) b49
  have b39 : ¬ v 39 := u6x0 (d13333 v h) (neg2 b41) b78 (neg2 b29) (neg2 b48) (neg2 b6)
  have b32 : v 32 := u8x0 (d10556 v h) b78 b89 (neg2 b50) (neg2 b41) (neg2 b63) (neg2 b6) (neg2 b48)
  have b55 : v 55 := u5x2 h.g26.c4469 (neg2 b84) b49 (neg2 b63) (neg2 b70)
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b88 : ¬ v 88 := u4x3 h.g38.c7037 (neg2 b69) b39 b77
  have b75 : v 75 := u4x2 h.g36.c6658 (neg2 b55) b39 b89
  have b90 : v 90 := u11x8 (d13376 v h) (neg2 b32) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b42 (neg2 b29)
  have b28 : v 28 := u4x1 h.g15.c3012 (neg2 b91) b56 (neg2 b60)
  have b26 : v 26 := u4x0 h.g39.c7177 (neg2 b75) (neg2 b82) b88
  have b19 : v 19 := u7x0 (d12479 v h) (neg2 b6) (neg2 b82) (neg2 b7) (neg2 b75) b68 b62
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b21 : ¬ v 21 := u4x2 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b28)
  exact u4x4 h.g12.c2340 (neg2 b90) b20 b56 b21

theorem d14194 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b89 : ¬ v 89 := u4x3 h.g38.c7106 b5 b33 (neg2 b82)
  have b42 : ¬ v 42 := u3x0 (d14191 v h) b33 b5
  have b29 : v 29 := u3x0 (d14192 v h) b33 b5
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b69 : v 69 := u4x3 h.g17.c3274 (neg2 b82) b33 b34
  have b68 : ¬ v 68 := u4x3 h.g17.c3275 (neg2 b82) b33 b34
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b63 : v 63 := u5x3 h.g22.c3998 (neg2 b91) b42 b40 (neg2 b69)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b49 : v 49 := u3x0 (d14193 v h) b33 b5
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  exact u4x4 h.g30.c4926 (neg2 b63) b43 b76 b83

theorem d14195 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b84 : ¬ v 84 := u8x6 (d13268 v h) b5 b35 b34 b43 (neg2 b29) b42 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b89 : ¬ v 89 := u4x3 h.g38.c7088 b5 b71 (neg2 b82)
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  exact u4x4 h.g42.c7589 b6 b34 b78 (neg2 b90)

theorem d14196 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 6 ∨ v 89 ∨ ¬ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b50 : v 50 := u7x1 (d14071 v h) b64 b34 b42 b43 b6 b5
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x0 (d14195 v h) (neg2 b29) b42 b5
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b32 : ¬ v 32 := u11x0 (d13376 v h) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b90 b42 (neg2 b29)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  exact u4x4 h.g36.c6832 (neg2 b61) b32 b83 b90

theorem d14197 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 89 ∨ ¬ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b49 : ¬ v 49 := u4x0 (d14195 v h) (neg2 b29) b42 b5
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b50 : v 50 := u7x1 (d14071 v h) b64 b34 b42 b43 b6 b5
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b55 : v 55 := u6x0 (d14196 v h) b6 b89 (neg2 b29) b42 b5
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b85 : v 85 := u4x3 h.g38.c7096 b5 (neg2 b75) (neg2 b82)
  have b61 : v 61 := u5x3 h.g21.c3746 (neg2 b75) b40 (neg2 b55) (neg2 b69)
  have b91 : v 91 := u5x4 h.g41.c7528 (neg2 b69) b40 (neg2 b75) (neg2 b82)
  have b78 : ¬ v 78 := u5x3 h.g31.c5117 (neg2 b70) b43 b77 (neg2 b85)
  have b63 : v 63 := u5x3 h.g22.c3998 (neg2 b91) b42 b40 (neg2 b69)
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b71 : ¬ v 71 := u4x2 h.g30.c4935 (neg2 b63) b43 b83
  have b32 : ¬ v 32 := u11x0 (d13376 v h) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b90 b42 (neg2 b29)
  exact u4x4 h.g36.c6832 (neg2 b61) b32 b83 b90

theorem d14198 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 89 ∨ ¬ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b6 : v 6 := u5x0 (d14197 v h) b89 (neg2 b29) b42 b5
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b49 : ¬ v 49 := u4x0 (d14195 v h) (neg2 b29) b42 b5
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b85 : v 85 := u4x3 h.g38.c7096 b5 (neg2 b75) (neg2 b82)
  have b91 : v 91 := u5x4 h.g41.c7528 (neg2 b69) b40 (neg2 b75) (neg2 b82)
  have b78 : ¬ v 78 := u5x3 h.g31.c5117 (neg2 b70) b43 b77 (neg2 b85)
  have b63 : v 63 := u5x3 h.g22.c3998 (neg2 b91) b42 b40 (neg2 b69)
  have b39 : ¬ v 39 := u6x0 (d13333 v h) (neg2 b41) b78 (neg2 b29) (neg2 b48) (neg2 b6)
  have b71 : ¬ v 71 := u8x0 (d10553 v h) b40 b43 b34 b77 (neg2 b63) (neg2 b85) b49
  have b32 : v 32 := u4x2 h.g36.c6676 (neg2 b55) b39 b89
  exact u7x7 (d13393 v h) (neg2 b32) (neg2 b35) (neg2 b7) (neg2 b33) b71 (neg2 b29) (neg2 b47)

theorem d14199 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b49 : ¬ v 49 := u4x0 (d14195 v h) (neg2 b29) b42 b5
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b6 : v 6 := u5x0 (d14197 v h) b89 (neg2 b29) b42 b5
  have b55 : ¬ v 55 := u5x0 (d14198 v h) b89 (neg2 b29) b42 b5
  have b78 : ¬ v 78 := u5x0 h.g25.c4304 b43 b55 b62 (neg2 b70)
  have b84 : ¬ v 84 := u4x0 h.g26.c4467 b49 b55 b62
  have b39 : ¬ v 39 := u6x0 (d13333 v h) (neg2 b41) b78 (neg2 b29) (neg2 b48) (neg2 b6)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b32 : ¬ v 32 := u7x0 (d13393 v h) (neg2 b35) (neg2 b7) (neg2 b33) b71 (neg2 b29) (neg2 b47)
  have b56 : ¬ v 56 := u4x0 h.g47.c8343 b49 (neg2 b77) b42
  have b63 : ¬ v 63 := u4x0 h.g49.c8532 b49 (neg2 b77) b42
  have b91 : v 91 := u4x3 h.g38.c7054 (neg2 b69) b39 b32
  exact u4x4 h.g22.c3981 (neg2 b91) b42 b56 b63

theorem d14200 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b62 : ¬ v 62 := u4x1 (d12815 v h) b40 b42 (neg2 b29)
  have b69 : v 69 := u4x3 h.g6.c838 (neg2 b82) b5 b62
  have b49 : ¬ v 49 := u4x0 (d14195 v h) (neg2 b29) b42 b5
  have b89 : v 89 := u4x0 (d14199 v h) (neg2 b29) b42 b5
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b77 : v 77 := u4x2 h.g41.c7523 (neg2 b69) b40 (neg2 b89)
  exact u4x4 h.g49.c8532 (neg2 b63) b49 (neg2 b77) b42

theorem d14201 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b29 : ¬ v 29 := u3x0 (d14200 v h) b42 b5
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  exact u5x5 h.g24.c4118 (neg2 b71) b43 b54 (neg2 b63) (neg2 b70)

theorem d14202 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b89 : ¬ v 89 := u3x0 (d14201 v h) b42 b5
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b29 : ¬ v 29 := u3x0 (d14200 v h) b42 b5
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b56 : ¬ v 56 := u4x1 h.g23.c4019 b43 (neg2 b63) (neg2 b70)
  have b71 : ¬ v 71 := u5x0 h.g24.c4118 b43 b54 (neg2 b63) (neg2 b70)
  have b6 : v 6 := u5x1 h.g43.c7699 (neg2 b50) b34 (neg2 b83) b89
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b32 : v 32 := u8x0 (d10556 v h) b78 b89 (neg2 b50) (neg2 b41) (neg2 b63) (neg2 b6) (neg2 b48)
  have b35 : v 35 := u5x4 h.g17.c3339 (neg2 b85) b29 b56 b34
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d14203 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ v 71 ∨ v 78 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d14204 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 71 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b63 : ¬ v 63 := u3x0 (d14202 v h) b42 b5
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b89 : ¬ v 89 := u3x0 (d14201 v h) b42 b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b29 : ¬ v 29 := u3x0 (d14200 v h) b42 b5
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b32 : ¬ v 32 := u5x0 (d14203 v h) (neg2 b35) b71 b78 (neg2 b33)
  have b39 : ¬ v 39 := u6x0 (d10555 v h) b32 b78 (neg2 b41) (neg2 b6) (neg2 b48)
  have b46 : v 46 := u5x1 h.g38.c7081 (neg2 b70) b32 b39 b91
  have b4 : v 4 := u5x1 h.g35.c6541 (neg2 b50) b32 b39 b89
  exact u4x4 h.g1.c122 (neg2 b4) (neg2 b46) (neg2 b6) (neg2 b48)

theorem d14205 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b63 : ¬ v 63 := u3x0 (d14202 v h) b42 b5
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b89 : ¬ v 89 := u3x0 (d14201 v h) b42 b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b29 : ¬ v 29 := u3x0 (d14200 v h) b42 b5
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b77 : v 77 := u5x2 h.g41.c7519 (neg2 b69) b40 (neg2 b82) b91
  have b61 : ¬ v 61 := u4x0 h.g29.c4888 b29 b83 b90
  exact u4x4 h.g21.c3810 (neg2 b77) b42 b40 b61

theorem d14206 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 68 ∨ v 49 ∨ v 89 ∨ ¬ v 84 ∨ v 42 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  have b62 : ¬ v 62 := u5x3 h.g21.c3811 (neg2 b77) b42 b40 b68
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

theorem d14207 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b29 : ¬ v 29 := u3x0 (d14200 v h) b42 b5
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b89 : ¬ v 89 := u3x0 (d14201 v h) b42 b5
  have b63 : ¬ v 63 := u3x0 (d14202 v h) b42 b5
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b6 : v 6 := u3x0 (d14205 v h) b42 b5
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b71 : v 71 := u4x1 (d14204 v h) (neg2 b6) b42 b5
  have b61 : v 61 := u5x3 h.g24.c4115 (neg2 b71) b43 b54 (neg2 b70)
  have b83 : v 83 := u4x2 h.g29.c4890 (neg2 b61) b29 b43
  have b68 : ¬ v 68 := u4x0 h.g45.c7996 b34 (neg2 b83) b91
  have b77 : ¬ v 77 := u7x0 (d14206 v h) b68 b49 b89 (neg2 b84) b42 b40
  have b69 : ¬ v 69 := u5x0 h.g41.c7519 b40 b77 (neg2 b82) b91
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b55 : v 55 := u4x2 h.g17.c3283 (neg2 b83) b34 b69
  have b75 : ¬ v 75 := u4x0 h.g21.c3759 b40 (neg2 b62) b42
  exact u4x4 h.g47.c8305 (neg2 b55) b42 b75 b89

theorem d14208 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 77 ∨ v 89 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b42 : v 42 := u2x0 (d14207 v h) b5
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b54 : ¬ v 54 := u4x1 h.g15.c3049 b29 b34 b64
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  exact u4x4 h.g29.c4888 (neg2 b61) b29 b83 b90

theorem d14209 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 71 ∨ ¬ v 29 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b42 : v 42 := u2x0 (d14207 v h) b5
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b30 : v 30 := u4x0 h.g15.c3078 (neg2 b54) b34 b35
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  have b37 : ¬ v 37 := u3x1 (d13249 v h) (neg2 b30) (neg2 b29)
  have b44 : ¬ v 44 := u4x1 h.g3.c408 (neg2 b30) (neg2 b33) (neg2 b47)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d14210 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 89 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b42 : v 42 := u2x0 (d14207 v h) b5
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u5x2 h.g41.c7519 (neg2 b69) b40 (neg2 b82) b91
  have b29 : v 29 := u4x0 (d14208 v h) (neg2 b77) b89 b5
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b76 : ¬ v 76 := u4x0 h.g5.c682 b6 b5 b68
  have b54 : ¬ v 54 := u4x0 (d14209 v h) b71 (neg2 b29) b5
  have b61 : v 61 := u5x3 h.g25.c4277 (neg2 b77) b49 b54 (neg2 b70)
  have b83 : v 83 := u6x0 (d13798 v h) b43 (neg2 b42) (neg2 b61) (neg2 b77) b49
  have b50 : ¬ v 50 := u5x0 h.g43.c7699 b6 b34 (neg2 b83) b89
  have b90 : ¬ v 90 := u4x3 h.g42.c7592 b6 b34 (neg2 b83)
  have b57 : v 57 := u4x2 h.g22.c4006 b43 b50 b64
  exact u5x5 h.g39.c7195 (neg2 b57) b5 b76 (neg2 b82) b90

theorem d14211 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 89 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b91 : v 91 := u3x0 (d14210 v h) b89 b5
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b42 : v 42 := u2x0 (d14207 v h) b5
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b57 : v 57 := u4x2 h.g23.c4015 b43 (neg2 b56) b64
  have b84 : ¬ v 84 := u5x3 h.g48.c8348 (neg2 b56) b49 b35 (neg2 b91)
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b83 : v 83 := u6x0 (d13798 v h) b43 (neg2 b42) (neg2 b61) (neg2 b77) b49
  have b55 : v 55 := u6x1 (d13825 v h) b35 (neg2 b61) b49 b34 (neg2 b77)
  have b90 : ¬ v 90 := u4x3 h.g42.c7592 b6 b34 (neg2 b83)
  have b75 : ¬ v 75 := u5x2 h.g39.c7204 (neg2 b57) b5 (neg2 b82) b90
  have b76 : v 76 := u5x2 h.g39.c7195 (neg2 b57) b5 (neg2 b82) b90
  have b38 : v 38 := u4x1 h.g33.c6010 (neg2 b55) b75 b89
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  exact u6x6 (d13379 v h) (neg2 b68) (neg2 b41) b84 (neg2 b48) (neg2 b29) (neg2 b38)

theorem d14212 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b42 : v 42 := u2x0 (d14207 v h) b5
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u2x0 (d14194 v h) b5
  have b34 : ¬ v 34 := u4x2 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b48)
  have b64 : ¬ v 64 := u2x0 (d14190 v h) b5
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b91 : v 91 := u3x0 (d14210 v h) b89 b5
  have b29 : ¬ v 29 := u3x0 (d14211 v h) b89 b5
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b50 : v 50 := u4x1 h.g15.c3040 b29 b34 b64
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b35 : v 35 := u6x4 (d11351 v h) b29 b43 b49 (neg2 b85) (neg2 b70)
  have b57 : ¬ v 57 := u4x1 (d11624 v h) b83 b29 b90
  have b63 : ¬ v 63 := u5x0 h.g30.c4942 b43 b29 b83 b90
  have b56 : ¬ v 56 := u4x1 h.g23.c4016 b43 b57 (neg2 b70)
  have b28 : v 28 := u4x1 h.g15.c3009 (neg2 b91) b56 b63
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  exact u4x4 h.g12.c2410 b22 b26 b27 b64

theorem d14213 (v : Nat → Prop) (h : Inputs v) : v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected z
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b82 : v 82 := u2x0 (d14127 v h) b5
  have b48 : v 48 := u2x0 (d14189 v h) b5
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b42 : v 42 := u2x0 (d14207 v h) b5
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b69 : v 69 := u4x3 h.g6.c844 (neg2 b82) b5 b6
  have b89 : v 89 := u2x0 (d14212 v h) b5
  have b71 : v 71 := u4x1 h.g38.c7091 b5 b40 (neg2 b89)
  have b63 : v 63 := u4x2 h.g22.c3944 (neg2 b89) b40 (neg2 b69)
  have b77 : v 77 := u4x2 h.g41.c7523 (neg2 b69) b40 (neg2 b89)
  have b84 : v 84 := u4x3 h.g31.c5124 (neg2 b70) b43 (neg2 b71)
  exact u4x4 h.g49.c8529 (neg2 b63) b49 (neg2 b77) (neg2 b84)

theorem d14214 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected z)
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d14215 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 33 ∨ ¬ v 84 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  exact u7x7 (d12112 v h) (neg2 b89) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40

theorem d14216 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 70 ∨ v 43 ∨ v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b63 : ¬ v 63 := u4x0 h.g30.c4944 b43 b29 b83
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u5x5 h.g22.c3936 (neg2 b89) b40 (neg2 b55) b63 b42

theorem d14217 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 43 ∨ v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b48 : v 48 := u6x0 (d14216 v h) (neg2 b70) b43 b34 b29 (neg2 b89)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b33 : v 33 := u4x1 (d14215 v h) (neg2 b48) (neg2 b84) (neg2 b89)
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  exact u6x6 (d11351 v h) b29 b43 b49 (neg2 b85) b35 (neg2 b70)

theorem d14218 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b78 : ¬ v 78 := u4x0 (d10460 v h) b34 b43 b29
  have b70 : ¬ v 70 := u5x0 (d14217 v h) b43 b34 b29 (neg2 b89)
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b42 : v 42 := u7x3 (d10834 v h) (neg2 b89) (neg2 b7) b34 b49 (neg2 b5) b70
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d14219 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b43 : v 43 := u4x0 (d14218 v h) b34 b29 (neg2 b89)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b42 : v 42 := u7x3 (d10834 v h) (neg2 b89) (neg2 b7) b34 b49 (neg2 b5) b70
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  exact u5x5 h.g43.c7701 (neg2 b50) b6 b34 (neg2 b83) b48

theorem d14220 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 6 ∨ v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b43 : v 43 := u4x0 (d14218 v h) b34 b29 (neg2 b89)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b70 : v 70 := u4x0 (d14219 v h) b34 b29 (neg2 b89)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b69 : v 69 := u4x0 (d11666 v h) (neg2 b78) b6 (neg2 b50)
  exact u4x4 h.g22.c3944 (neg2 b89) b40 b63 (neg2 b69)

theorem d14221 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b43 : v 43 := u4x0 (d14218 v h) b34 b29 (neg2 b89)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b35 : v 35 := u5x0 (d14220 v h) b6 b34 b29 (neg2 b89)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  exact u5x5 h.g16.c3166 (neg2 b78) b29 b33 b34 b69

theorem d14222 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b43 : v 43 := u4x0 (d14218 v h) b34 b29 (neg2 b89)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b70 : v 70 := u4x0 (d14219 v h) b34 b29 (neg2 b89)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b6 : v 6 := u4x0 (d14221 v h) b34 b29 (neg2 b89)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b35 : v 35 := u5x1 (d9761 v h) b49 b42 (neg2 b84) (neg2 b70)
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b82 : v 82 := u7x1 (d10079 v h) (neg2 b63) b49 b48 b42 (neg2 b7) (neg2 b6)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b61 : ¬ v 61 := u5x0 h.g40.c7313 b33 (neg2 b75) (neg2 b82) (neg2 b89)
  exact u4x4 h.g21.c3756 (neg2 b75) b40 b61 b42

theorem d14223 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  exact u4x4 h.g49.c8541 (neg2 b63) b49 b35 b42

theorem d14224 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 33 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b42 : v 42 := u4x3 h.g49.c8541 (neg2 b63) b49 b35
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b69 : ¬ v 69 := u5x0 h.g41.c7535 b40 b33 b84 (neg2 b89)
  have b68 : ¬ v 68 := u4x0 h.g41.c7508 b33 b84 (neg2 b89)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b50 : ¬ v 50 := u5x2 h.g7.c856 (neg2 b83) b6 b62 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b43 : v 43 := u4x0 h.g23.c4011 b50 (neg2 b63) b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b71 : ¬ v 71 := u4x0 (d11659 v h) b54 b68 b6
  exact u4x4 h.g42.c7575 b6 b71 (neg2 b83) b48

theorem d14225 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 76 ∨ v 33 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b78 : ¬ v 78 := u5x0 h.g16.c3160 b29 b33 b62 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b85 : ¬ v 85 := u5x4 h.g28.c4682 (neg2 b54) b29 b75 b82
  exact u4x4 h.g42.c7579 b6 (neg2 b76) b78 b85

theorem d14226 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 33 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b35 : v 35 := u4x0 (d14224 v h) b33 b6 (neg2 b89)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b76 : v 76 := u4x2 h.g49.c8523 (neg2 b63) b49 b42
  have b40 : v 40 := u5x0 (d14225 v h) (neg2 b76) b33 b29 (neg2 b89)
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b83 : v 83 := u4x3 h.g30.c4944 (neg2 b63) b43 b29
  have b50 : v 50 := u4x1 h.g23.c4011 b43 (neg2 b63) b49
  exact u5x5 h.g43.c7692 (neg2 b50) b6 (neg2 b76) (neg2 b83) b48

theorem d14227 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b35 : v 35 := u4x0 (d14224 v h) b33 b6 (neg2 b89)
  have b42 : ¬ v 42 := u4x3 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b35)
  have b63 : ¬ v 63 := u4x0 (d14226 v h) b33 b29 (neg2 b89)
  have b40 : v 40 := u4x1 h.g22.c3945 (neg2 b89) b63 b42
  have b68 : ¬ v 68 := u4x3 h.g18.c3458 (neg2 b89) b33 b63
  have b70 : v 70 := u4x3 h.g18.c3457 (neg2 b89) b33 b63
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  exact u4x4 (d11683 v h) (neg2 b71) b68 (neg2 b50) b6

theorem d14228 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 70 ∨ v 35 ∨ v 48 ∨ v 6 ∨ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b85 : ¬ v 85 := u6x3 (d11351 v h) b29 b43 b49 b35 (neg2 b70)
  have b78 : ¬ v 78 := u4x0 (d10388 v h) b35 b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b71 : v 71 := u4x1 h.g42.c7570 b6 b78 b85
  have b54 : ¬ v 54 := u4x0 h.g47.c8295 b35 (neg2 b84) b49
  exact u5x5 h.g24.c4121 (neg2 b71) b43 b54 b48 (neg2 b70)

theorem d14229 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 71 ∨ ¬ v 70 ∨ ¬ v 42 ∨ v 35 ∨ v 48 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u4x4 h.g12.c2410 b22 b26 b27 b64

theorem d14230 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 63 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b33 : v 33 := u3x0 (d14227 v h) b29 (neg2 b89)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b70 : v 70 := u4x3 h.g22.c3943 (neg2 b89) b40 b63
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b42 : v 42 := u4x3 h.g22.c3945 (neg2 b89) b40 b63
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b62 : ¬ v 62 := u4x0 h.g40.c7334 b40 b76 (neg2 b89)
  have b54 : v 54 := u7x0 (d14229 v h) (neg2 b71) (neg2 b70) (neg2 b42) b35 b48 b6
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b64 : ¬ v 64 := u4x1 (d11710 v h) b91 b29 b84
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  have b50 : v 50 := u6x3 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b64 (neg2 b34)
  exact u4x4 (d11683 v h) (neg2 b71) b68 (neg2 b50) b6

theorem d14231 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 63 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b78 : v 78 := u4x0 (d14230 v h) b63 b29 (neg2 b89)
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b33 : v 33 := u3x0 (d14227 v h) b29 (neg2 b89)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b70 : v 70 := u4x3 h.g22.c3943 (neg2 b89) b40 b63
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b62 : v 62 := u5x3 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b35
  have b76 : ¬ v 76 := u5x2 h.g45.c8038 (neg2 b70) b48 b84 b91
  exact u5x5 h.g40.c7331 (neg2 b62) b40 b76 (neg2 b82) (neg2 b89)

theorem d14232 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b33 : v 33 := u3x0 (d14227 v h) b29 (neg2 b89)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b42 : v 42 := u4x3 h.g22.c3945 (neg2 b89) b40 b63
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b70 : v 70 := u4x3 h.g22.c3943 (neg2 b89) b40 b63
  have b78 : v 78 := u4x0 (d14230 v h) b63 b29 (neg2 b89)
  have b50 : ¬ v 50 := u4x3 (d11666 v h) b69 (neg2 b78) b6
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b85 : ¬ v 85 := u4x3 (d11535 v h) (neg2 b57) (neg2 b78) b29
  have b54 : ¬ v 54 := u4x0 (d14231 v h) b63 b29 (neg2 b89)
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b71 : ¬ v 71 := u7x1 (d14229 v h) b54 (neg2 b70) (neg2 b42) b35 b48 b6
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b30 : ¬ v 30 := u7x0 (d12375 v h) b85 b71 (neg2 b41) (neg2 b33) (neg2 b5) (neg2 b34)
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b14 : v 14 := u4x0 h.g46.c8106 b35 (neg2 b84) b49
  have b86 : ¬ v 86 := u5x0 h.g18.c3360 b30 b56 b63 b35
  have b8 : ¬ v 8 := u3x1 (d13254 v h) (neg2 b14) (neg2 b42)
  exact u4x4 h.g27.c4513 b8 b29 (neg2 b78) b86

theorem d14233 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b33 : v 33 := u3x0 (d14227 v h) b29 (neg2 b89)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b63 : v 63 := u3x0 (d14232 v h) b29 (neg2 b89)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b56 : ¬ v 56 := u4x2 h.g26.c4455 (neg2 b83) b48 b49
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b62 : ¬ v 62 := u5x0 (d13117 v h) (neg2 b89) b40 b48 (neg2 b83)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b42 : v 42 := u4x3 h.g49.c8541 (neg2 b63) b49 b35
  have b54 : ¬ v 54 := u5x2 h.g16.c3153 (neg2 b78) b29 b62 b35
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b70 : ¬ v 70 := u7x2 (d14229 v h) b54 (neg2 b71) (neg2 b42) b35 b48 b6
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b50 : ¬ v 50 := u4x2 h.g7.c862 (neg2 b83) b6 b69
  have b57 : ¬ v 57 := u4x1 (d11641 v h) b76 (neg2 b78) b90
  exact u4x4 h.g15.c3036 b29 b50 b57 b35

theorem d14234 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b78 : ¬ v 78 := u3x0 (d14233 v h) b29 (neg2 b89)
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b33 : v 33 := u3x0 (d14227 v h) b29 (neg2 b89)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b63 : v 63 := u3x0 (d14232 v h) b29 (neg2 b89)
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b56 : ¬ v 56 := u4x2 h.g26.c4455 (neg2 b83) b48 b49
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b42 : v 42 := u4x3 h.g49.c8541 (neg2 b63) b49 b35
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b85 : ¬ v 85 := u4x3 (d11566 v h) b56 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b4 : ¬ v 4 := u7x0 (d10702 v h) b90 (neg2 b7) b76 (neg2 b63) (neg2 b42) (neg2 b5)
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b88 : ¬ v 88 := u5x0 h.g7.c988 b4 b56 b6 b70
  have b26 : v 26 := u4x0 h.g39.c7172 b74 b40 (neg2 b89)
  have b27 : v 27 := u4x0 h.g42.c7654 b74 (neg2 b83) b88
  exact u4x4 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b27) (neg2 b34)

theorem d14235 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 70 ∨ v 84 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b32 : ¬ v 32 := u4x0 h.g3.c395 (neg2 b39) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  exact u4x4 h.g38.c7077 (neg2 b70) b46 b32 b84

theorem d14236 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u3x0 (d14222 v h) b29 (neg2 b89)
  have b6 : ¬ v 6 := u3x0 (d14223 v h) (neg2 b34) (neg2 b89)
  have b33 : v 33 := u3x0 (d14227 v h) b29 (neg2 b89)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b63 : v 63 := u3x0 (d14232 v h) b29 (neg2 b89)
  have b42 : v 42 := u4x3 h.g49.c8541 (neg2 b63) b49 b35
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b84 : ¬ v 84 := u4x3 h.g49.c8538 (neg2 b63) b49 b35
  have b76 : ¬ v 76 := u4x1 h.g42.c7584 b6 (neg2 b83) b48
  have b71 : v 71 := u4x1 h.g42.c7575 b6 (neg2 b83) b48
  have b62 : ¬ v 62 := u5x0 (d13117 v h) (neg2 b89) b40 b48 (neg2 b83)
  have b70 : v 70 := u3x0 (d14234 v h) b29 (neg2 b89)
  have b43 : v 43 := u6x0 (d14228 v h) (neg2 b70) b35 b48 b6 b29
  have b77 : v 77 := u4x2 h.g45.c8034 (neg2 b70) b48 (neg2 b83)
  have b54 : v 54 := u7x0 (d14229 v h) (neg2 b71) (neg2 b70) (neg2 b42) b35 b48 b6
  have b82 : v 82 := u5x3 h.g47.c8283 (neg2 b54) b35 (neg2 b77) b49
  have b57 : v 57 := u4x2 h.g15.c3045 b29 (neg2 b54) b35
  have b39 : ¬ v 39 := u5x0 (d14235 v h) (neg2 b43) (neg2 b70) b84 (neg2 b34)
  have b46 : v 46 := u4x1 h.g37.c6876 (neg2 b63) b76 b39
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b88 : ¬ v 88 := u5x4 h.g36.c6713 (neg2 b57) b4 b76 b39
  have b60 : v 60 := u4x2 h.g16.c3126 b32 (neg2 b54) b35
  have b81 : ¬ v 81 := u5x0 h.g16.c3234 b32 (neg2 b54) b62 b35
  have b22 : v 22 := u4x0 h.g27.c4555 (neg2 b71) b81 b88
  have b26 : v 26 := u5x1 h.g39.c7277 (neg2 b60) b76 (neg2 b82) (neg2 b89)
  exact u4x4 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b26) (neg2 b47)

theorem d14237 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 76 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b42 : v 42 := u4x3 h.g49.c8523 (neg2 b63) b49 b76
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b84 : ¬ v 84 := u4x3 h.g49.c8520 (neg2 b63) b49 b76
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b48 : v 48 := u4x3 h.g42.c7593 b6 b34 (neg2 b83)
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b85 : v 85 := u4x3 h.g42.c7591 b6 b34 (neg2 b83)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b77 : ¬ v 77 := u5x0 h.g25.c4280 b49 b54 (neg2 b63) (neg2 b70)
  exact u5x5 h.g31.c5114 (neg2 b70) b43 b77 b84 (neg2 b85)

theorem d14238 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 48 ∨ v 63 ∨ ¬ v 70 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b42 : v 42 := u4x3 h.g22.c3945 (neg2 b89) b40 b63
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b54 : ¬ v 54 := u9x3 (d13817 v h) b63 (neg2 b89) (neg2 b42) (neg2 b33) (neg2 b70) b49 b34 (neg2 b77)
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b26 : ¬ v 26 := u5x0 (d13823 v h) (neg2 b5) b54 (neg2 b48) (neg2 b77)
  have b83 : v 83 := u6x0 (d13798 v h) b43 (neg2 b42) (neg2 b61) (neg2 b77) b49
  have b28 : v 28 := u4x3 h.g14.c2973 (neg2 b89) b26 b63
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  exact u4x4 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b28) (neg2 b42)

theorem d14239 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 76 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b63 : ¬ v 63 := u5x0 (d14237 v h) b76 (neg2 b70) b6 (neg2 b29)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g40.c7334 b40 b76 (neg2 b89)
  have b42 : v 42 := u4x3 h.g22.c3945 (neg2 b89) b40 b63
  have b77 : ¬ v 77 := u5x0 (d14238 v h) (neg2 b48) b63 (neg2 b70) (neg2 b89)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b56 : ¬ v 56 := u4x2 h.g26.c4476 (neg2 b84) b49 b62
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  exact u8x8 (d13941 v h) (neg2 b5) (neg2 b85) (neg2 b84) b56 b34 b49 (neg2 b48) (neg2 b42)

theorem d14240 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 76 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b48 : ¬ v 48 := u5x0 (d14239 v h) b76 (neg2 b70) b6 (neg2 b89)
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b63 : ¬ v 63 := u5x0 (d14237 v h) b76 (neg2 b70) b6 (neg2 b29)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b82 : v 82 := u5x3 h.g43.c7698 (neg2 b50) b6 b34 b48
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b42 : v 42 := u4x1 h.g47.c8316 (neg2 b55) (neg2 b77) b49
  have b33 : v 33 := u4x2 (d14168 v h) (neg2 b29) (neg2 b42) (neg2 b82)
  exact u9x9 (d13817 v h) b63 (neg2 b89) (neg2 b42) (neg2 b54) (neg2 b33) (neg2 b70) b49 b34 (neg2 b77)

theorem d14241 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b63 : ¬ v 63 := u5x0 (d14237 v h) b76 (neg2 b70) b6 (neg2 b29)
  have b43 : v 43 := u5x0 (d14240 v h) b76 (neg2 b70) b6 (neg2 b89)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b42 : v 42 := u4x3 h.g22.c3945 (neg2 b89) b40 b63
  have b35 : v 35 := u4x3 h.g18.c3465 (neg2 b89) b33 b34
  exact u3x3 (d13256 v h) (neg2 b35) (neg2 b42) (neg2 b29)

theorem d14242 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 63 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b42 : v 42 := u4x3 h.g22.c3945 (neg2 b89) b40 b63
  have b35 : v 35 := u4x3 h.g18.c3465 (neg2 b89) b33 b34
  exact u3x3 (d13256 v h) (neg2 b35) (neg2 b42) (neg2 b29)

theorem d14243 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 69 ∨ v 43 ∨ v 6 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  exact u4x4 (d11666 v h) b69 (neg2 b78) b6 (neg2 b50)

theorem d14244 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 63 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b43 : ¬ v 43 := u3x0 (d14242 v h) b63 (neg2 b89)
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b69 : ¬ v 69 := u4x3 h.g22.c3944 (neg2 b89) b40 b63
  have b48 : v 48 := u5x0 (d14243 v h) b69 b43 b6 b34
  have b77 : ¬ v 77 := u5x0 (d14238 v h) (neg2 b48) b63 (neg2 b70) (neg2 b89)
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  exact u8x8 (d13941 v h) (neg2 b5) (neg2 b85) (neg2 b84) b56 b34 b49 (neg2 b48) (neg2 b42)

theorem d14245 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b76 : v 76 := u4x0 (d14241 v h) (neg2 b70) b6 (neg2 b89)
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b43 : ¬ v 43 := u3x0 (d14242 v h) b63 (neg2 b89)
  have b42 : ¬ v 42 := u5x0 (d14244 v h) b63 (neg2 b70) b6 (neg2 b89)
  have b40 : v 40 := u4x1 h.g22.c3945 (neg2 b89) b63 b42
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b33 : ¬ v 33 := u3x0 (d13237 v h) (neg2 b40) (neg2 b29)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b68 : ¬ v 68 := u4x3 h.g18.c3464 (neg2 b89) b33 b34
  exact u4x4 h.g5.c673 (neg2 b76) b6 (neg2 b50) b68

theorem d14246 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b63 : v 63 := u4x0 (d14245 v h) (neg2 b70) b6 (neg2 b89)
  have b76 : v 76 := u4x0 (d14241 v h) (neg2 b70) b6 (neg2 b89)
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b50 : v 50 := u4x1 h.g23.c4011 b43 (neg2 b63) b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4019 b43 (neg2 b63) (neg2 b70)
  have b68 : v 68 := u4x3 h.g5.c673 (neg2 b76) b6 (neg2 b50)
  have b33 : v 33 := u5x1 h.g18.c3446 (neg2 b89) b56 b34 (neg2 b68)
  have b90 : ¬ v 90 := u4x0 h.g18.c3473 b34 b56 (neg2 b68)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b84 : ¬ v 84 := u5x3 h.g49.c8536 (neg2 b63) b49 b35 b90
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  exact u4x4 h.g45.c7993 (neg2 b68) b34 b84 b91

theorem d14247 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b76 : v 76 := u4x0 (d14241 v h) (neg2 b70) b6 (neg2 b89)
  have b43 : v 43 := u4x0 (d14246 v h) (neg2 b70) b6 (neg2 b89)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  exact u4x4 h.g43.c7806 (neg2 b54) b34 b82 b48

theorem d14248 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b70 : ¬ v 70 := u3x0 (d14247 v h) b6 (neg2 b89)
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b40 : ¬ v 40 := u3x1 (d13237 v h) (neg2 b33) (neg2 b29)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b69 : v 69 := u5x1 (d14243 v h) b48 b43 b6 b34
  exact u4x4 h.g22.c3944 (neg2 b89) b40 b63 (neg2 b69)

theorem d14249 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected z)
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b29 : v 29 := u2x0 (d14236 v h) (neg2 b89)
  have b34 : ¬ v 34 := u3x1 (d13238 v h) (neg2 b41) (neg2 b29)
  have b6 : v 6 := u2x0 (d14248 v h) (neg2 b89)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b70 : v 70 := u7x6 (d10834 v h) (neg2 b89) (neg2 b7) b34 b42 b49 (neg2 b5)
  have b62 : ¬ v 62 := u4x2 h.g22.c3948 (neg2 b89) b40 b42
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b82 : v 82 := u7x1 (d10079 v h) (neg2 b63) b49 b48 b42 (neg2 b7) (neg2 b6)
  have b35 : v 35 := u4x2 h.g49.c8535 (neg2 b63) b49 b83
  have b75 : v 75 := u4x2 h.g47.c8307 (neg2 b55) b42 b49
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b61 : ¬ v 61 := u5x0 h.g40.c7313 b33 (neg2 b75) (neg2 b82) (neg2 b89)
  exact u4x4 h.g21.c3756 (neg2 b75) b40 b61 b42

theorem d14250 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 6 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b35 : v 35 := u5x1 (d9772 v h) b42 b49 b43 (neg2 b70)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b62 : ¬ v 62 := u4x2 h.g21.c3759 (neg2 b75) b40 b42
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b29 : v 29 := u4x1 h.g29.c4890 (neg2 b61) b83 b43
  have b82 : ¬ v 82 := u9x1 (d12480 v h) (neg2 b6) (neg2 b7) (neg2 b5) (neg2 b75) b56 b68 (neg2 b90) b62
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b39 : ¬ v 39 := u6x0 (d14102 v h) b89 (neg2 b29) (neg2 b50) (neg2 b6) b82
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  exact u8x8 (d14101 v h) (neg2 b60) b83 b76 (neg2 b35) b49 (neg2 b29) b43 b42

theorem d14251 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b70 : ¬ v 70 := u4x0 (d14250 v h) (neg2 b6) b43 b34
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b55 : ¬ v 55 := u6x3 (d12758 v h) b33 b40 b70 b34 b42
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b82 : v 82 := u4x3 (d11686 v h) b75 (neg2 b50) b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b64 : ¬ v 64 := u4x1 (d11600 v h) b77 b84 b43
  have b35 : v 35 := u5x4 h.g16.c3252 (neg2 b82) b33 b55 b62
  have b91 : v 91 := u5x3 (d9269 v h) b33 b40 (neg2 b82) b62
  have b71 : ¬ v 71 := u4x0 (d11616 v h) b68 b61 (neg2 b50)
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  have b76 : v 76 := u5x2 h.g49.c8522 (neg2 b63) b49 b42 (neg2 b91)
  have b32 : ¬ v 32 := u11x0 (d13376 v h) (neg2 b35) b89 (neg2 b7) b71 b40 (neg2 b50) (neg2 b47) b90 b42 (neg2 b29)
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b26 : v 26 := u4x1 h.g14.c2783 (neg2 b82) b62 (neg2 b67)
  have b27 : v 27 := u5x1 h.g45.c7959 (neg2 b67) (neg2 b76) b84 b48
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d14252 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b33 : v 33 := u4x0 (d14251 v h) (neg2 b6) b43 b34
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b61 : ¬ v 61 := u5x1 (d14104 v h) b35 b56 b34 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  have b82 : v 82 := u4x3 (d11686 v h) b75 (neg2 b50) b89
  exact u4x4 h.g14.c2782 (neg2 b82) b26 b62 b69

theorem d14253 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 40 ∨ v 35 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b69 : v 69 := u5x1 (d14243 v h) b48 b43 b6 b34
  have b75 : v 75 := u4x0 (d11742 v h) (neg2 b50) b89 (neg2 b78)
  have b55 : v 55 := u5x2 h.g25.c4311 (neg2 b78) b43 b48 b49
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  exact u5x5 h.g21.c3746 (neg2 b75) b40 (neg2 b55) b61 (neg2 b69)

theorem d14254 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 50 ∨ v 40 ∨ ¬ v 33 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b82 : v 82 := u5x3 h.g43.c7696 (neg2 b50) b6 b34 b89
  have b48 : v 48 := u5x0 (d14253 v h) b40 b35 b43 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b69 : ¬ v 69 := u4x3 h.g21.c3755 (neg2 b75) b40 b61
  have b78 : ¬ v 78 := u4x1 (d11666 v h) b69 b6 (neg2 b50)
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b29 : v 29 := u6x0 (d11351 v h) b43 b49 (neg2 b85) b35 (neg2 b70)
  have b62 : ¬ v 62 := u4x0 h.g40.c7342 b40 (neg2 b75) b90
  have b21 : ¬ v 21 := u4x1 (d13990 v h) (neg2 b82) b62 b69
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b84 : ¬ v 84 := u4x2 h.g46.c8133 b21 b35 b49
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b56 : v 56 := u5x2 h.g11.c2199 (neg2 b85) b15 b63 b21
  exact u4x4 h.g25.c4287 (neg2 b77) b49 (neg2 b56) b61

theorem d14257 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 85 ∨ ¬ v 42 ∨ ¬ v 48 ∨ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b56 : ¬ v 56 := u5x0 h.g48.c8347 b49 b35 (neg2 b84) b89
  exact u8x8 (d13941 v h) (neg2 b5) (neg2 b85) (neg2 b84) b56 b34 b49 (neg2 b48) (neg2 b42)

theorem d14258 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 40 ∨ ¬ v 33 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : v 48 := u5x0 (d14253 v h) b40 b35 b43 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b83 : ¬ v 83 := u5x3 h.g43.c7699 (neg2 b50) b6 b34 b89
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b75 : ¬ v 75 := u6x0 (d14254 v h) (neg2 b50) b40 (neg2 b33) b43 b34
  have b78 : ¬ v 78 := u4x2 (d11720 v h) (neg2 b50) b75 b43
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b84 : ¬ v 84 := u6x0 (d14257 v h) (neg2 b85) (neg2 b42) (neg2 b48) b35 b34
  have b77 : v 77 := u4x2 h.g31.c5115 (neg2 b70) b43 b84
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b54 : v 54 := u5x2 h.g25.c4277 (neg2 b77) b49 b61 (neg2 b70)
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  exact u4x4 h.g33.c5790 b3 b71 b78 b45

theorem d14259 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 78 ∨ v 71 ∨ ¬ v 57 ∨ ¬ v 33 ∨ v 6 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b83 : ¬ v 83 := u4x0 h.g17.c3294 b34 (neg2 b54) b35
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  exact u9x9 (d10930 v h) b78 b83 b4 (neg2 b47) b71 (neg2 b33) b34 (neg2 b57) b6

theorem d14260 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 71 ∨ ¬ v 77 ∨ ¬ v 57 ∨ ¬ v 42 ∨ ¬ v 48 ∨ v 40 ∨ ¬ v 33 ∨ v 6 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b54 : ¬ v 54 := u7x0 (d14259 v h) b78 b71 (neg2 b57) (neg2 b33) b6 b34
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  have b26 : ¬ v 26 := u5x0 (d13823 v h) (neg2 b5) b54 (neg2 b48) (neg2 b77)
  have b55 : v 55 := u6x1 (d13825 v h) b35 (neg2 b61) b49 b34 (neg2 b77)
  have b74 : ¬ v 74 := u9x0 (d13768 v h) (neg2 b41) (neg2 b61) b84 b90 (neg2 b5) (neg2 b33) (neg2 b57) (neg2 b48)
  have b88 : v 88 := u4x3 h.g39.c7171 b26 b74 b40
  have b4 : v 4 := u4x0 h.g34.c6437 b71 b78 (neg2 b88)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u4x4 h.g36.c6676 (neg2 b55) b39 b32 b89

theorem d14261 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 76 ∨ ¬ v 78 ∨ ¬ v 77 ∨ v 40 ∨ v 35 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b48 : v 48 := u5x0 (d14253 v h) b40 b35 b43 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b83 : v 83 := u6x0 (d13798 v h) b43 (neg2 b42) (neg2 b61) (neg2 b77) b49
  have b54 : ¬ v 54 := u5x2 h.g17.c3291 (neg2 b83) b34 (neg2 b61) b35
  have b90 : ¬ v 90 := u4x3 h.g42.c7592 b6 b34 (neg2 b83)
  have b68 : v 68 := u4x3 h.g5.c664 (neg2 b76) b6 b54
  have b56 : ¬ v 56 := u6x0 (d10874 v h) b90 (neg2 b78) b40 b43 b49
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  exact u5x5 h.g19.c3497 (neg2 b91) b35 b56 (neg2 b61) (neg2 b68)

theorem d14262 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 40 ∨ ¬ v 33 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : v 48 := u5x0 (d14253 v h) b40 b35 b43 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 (d14258 v h) b40 (neg2 b33) b43 b34
  have b57 : v 57 := u4x2 h.g22.c4007 b43 b50 (neg2 b70)
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b84 : ¬ v 84 := u5x0 (d10313 v h) b49 (neg2 b77) b35 (neg2 b70)
  have b71 : ¬ v 71 := u4x2 h.g31.c5124 (neg2 b70) b43 b84
  have b78 : v 78 := u10x0 (d14260 v h) b71 (neg2 b77) (neg2 b57) (neg2 b42) (neg2 b48) b40 (neg2 b33) b6 b34
  have b76 : v 76 := u4x1 (d11638 v h) (neg2 b57) (neg2 b78) b43
  have b61 : ¬ v 61 := u8x0 (d14261 v h) (neg2 b76) (neg2 b78) (neg2 b77) b40 b35 b43 b34
  have b54 : v 54 := u5x2 h.g25.c4277 (neg2 b77) b49 b61 (neg2 b70)
  have b31 : v 31 := u4x0 h.g15.c3105 (neg2 b54) b34 b35
  have b45 : ¬ v 45 := u4x1 h.g3.c412 (neg2 b31) (neg2 b33) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b38 : ¬ v 38 := u3x1 (d13245 v h) (neg2 b31) (neg2 b29)
  exact u4x4 h.g33.c5796 b3 b71 b38 b45

theorem d14263 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 33 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b48 : v 48 := u5x0 (d14253 v h) b40 b35 b43 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b42 : v 42 := u5x0 (d9772 v h) b35 b49 b43 (neg2 b70)
  have b77 : ¬ v 77 := u5x0 (d14262 v h) b40 (neg2 b33) b43 b34
  have b84 : v 84 := u4x3 h.g31.c5115 (neg2 b70) b43 b77
  have b78 : ¬ v 78 := u4x3 h.g31.c5118 (neg2 b70) b43 b77
  have b85 : ¬ v 85 := u6x1 (d14257 v h) (neg2 b84) (neg2 b42) (neg2 b48) b35 b34
  exact u4x4 h.g42.c7588 b6 b34 b78 b85

theorem d14264 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b40 : v 40 := u4x0 (d14263 v h) (neg2 b33) b43 b34
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b29 : ¬ v 29 := u3x2 (d13237 v h) (neg2 b33) (neg2 b40)
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  exact u4x4 (d10460 v h) (neg2 b78) b34 b43 b29

theorem d14265 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 78 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b71 : ¬ v 71 := u3x0 (d10871 v h) (neg2 b78) b43
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b33 : ¬ v 33 := u3x0 (d14264 v h) b43 b34
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b56 : ¬ v 56 := u4x1 h.g23.c4023 b43 b48 b49
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b55 : v 55 := u5x2 h.g25.c4311 (neg2 b78) b43 b48 b49
  have b82 : v 82 := u5x3 h.g43.c7696 (neg2 b50) b6 b34 b89
  have b75 : v 75 := u4x0 (d11742 v h) (neg2 b50) b89 (neg2 b78)
  have b42 : ¬ v 42 := u4x1 (d14168 v h) (neg2 b29) b33 (neg2 b82)
  have b35 : v 35 := u4x3 h.g17.c3276 (neg2 b82) b33 b34
  have b68 : ¬ v 68 := u4x3 h.g17.c3275 (neg2 b82) b33 b34
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b76 : ¬ v 76 := u4x0 h.g5.c673 b6 (neg2 b50) b68
  have b70 : ¬ v 70 := u4x0 h.g31.c5118 b43 b77 (neg2 b78)
  have b60 : ¬ v 60 := u8x0 (d14101 v h) b83 b76 (neg2 b35) b49 (neg2 b29) b43 b42
  have b85 : ¬ v 85 := u4x3 (d11566 v h) b56 b6 b70
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b40 : v 40 := u6x1 (d12758 v h) b33 b70 (neg2 b55) b34 b42
  have b39 : v 39 := u4x0 h.g20.c3612 (neg2 b55) b60 b42
  have b32 : ¬ v 32 := u6x1 (d13435 v h) b85 (neg2 b7) b71 (neg2 b35) (neg2 b29)
  have b61 : ¬ v 61 := u5x0 h.g40.c7312 b33 (neg2 b75) (neg2 b82) b90
  have b4 : ¬ v 4 := u4x0 h.g0.c100 (neg2 b39) (neg2 b5) (neg2 b40)
  have b81 : ¬ v 81 := u5x3 h.g35.c6538 (neg2 b50) b4 b32 b89
  exact u9x9 (d9408 v h) b61 b34 (neg2 b47) (neg2 b41) (neg2 b75) (neg2 b55) b68 b42 b81

theorem d14266 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b33 : ¬ v 33 := u3x0 (d14264 v h) b43 b34
  have b29 : v 29 := u4x3 (d10460 v h) (neg2 b78) b34 b43
  have b48 : v 48 := u4x0 (d14265 v h) (neg2 b78) b43 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : v 35 := u6x0 (d11753 v h) b49 b33 b43 b34 (neg2 b70)
  have b77 : v 77 := u4x2 h.g31.c5118 (neg2 b70) b43 (neg2 b78)
  have b42 : ¬ v 42 := u3x1 (d13256 v h) (neg2 b35) (neg2 b29)
  have b55 : ¬ v 55 := u4x0 h.g47.c8314 b42 (neg2 b77) b89
  exact u6x6 (d14017 v h) (neg2 b78) b55 b42 b43 (neg2 b70) b49

theorem d14267 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 40 ∨ ¬ v 70 ∨ v 90 ∨ ¬ v 85 ∨ v 33 ∨ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b84 : v 84 := u5x3 h.g31.c5114 (neg2 b70) b43 b77 (neg2 b85)
  exact u4x4 h.g26.c4467 (neg2 b84) b49 b55 b62

end Cached8101.SevenCore
