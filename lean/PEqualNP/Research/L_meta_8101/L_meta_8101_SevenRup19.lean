import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup18

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d14268 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr z)
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b6 : ¬ v 6 := u3x0 (d14252 v h) b43 b34
  have b33 : ¬ v 33 := u3x0 (d14264 v h) b43 b34
  have b78 : ¬ v 78 := u3x0 (d14266 v h) b43 b34
  have b48 : v 48 := u4x3 h.g42.c7590 b6 b34 b78
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b35 : v 35 := u6x0 (d11753 v h) b49 b33 b43 b34 (neg2 b70)
  have b42 : v 42 := u7x0 (d14267 v h) b40 (neg2 b70) b90 (neg2 b85) b33 b43
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b56 : ¬ v 56 := u4x2 h.g26.c4476 (neg2 b84) b49 b62
  exact u8x8 (d13941 v h) (neg2 b5) (neg2 b85) (neg2 b84) b56 b34 b49 (neg2 b48) (neg2 b42)

theorem d14269 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 29 ∨ v 78 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b35 : v 35 := u4x3 h.g15.c3060 b29 b33 b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b61 : v 61 := u5x3 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b68
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  have b62 : ¬ v 62 := u4x2 h.g21.c3759 (neg2 b75) b40 b42
  have b85 : ¬ v 85 := u4x3 h.g29.c4889 (neg2 b61) b29 b83
  have b82 : ¬ v 82 := u9x1 (d12480 v h) (neg2 b6) (neg2 b7) (neg2 b5) (neg2 b75) b56 b68 (neg2 b90) b62
  have b32 : v 32 := u7x0 (d12775 v h) b78 b85 (neg2 b6) b89 (neg2 b41) (neg2 b55)
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b4 : ¬ v 4 := u4x0 h.g0.c81 (neg2 b32) (neg2 b7) (neg2 b35)
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b88 : ¬ v 88 := u5x0 h.g7.c983 b4 b56 b63 (neg2 b64)
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b26 : v 26 := u4x0 h.g39.c7189 b33 b40 b88
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d14270 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 82 ∨ v 77 ∨ v 84 ∨ v 85 ∨ ¬ v 64 ∨ v 42 ∨ v 78 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b74 : ¬ v 74 := u4x1 h.g34.c6445 b4 b78 b85
  have b88 : ¬ v 88 := u5x4 h.g37.c6896 (neg2 b64) b4 b77 b84
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  have b26 : v 26 := u4x0 h.g39.c7186 b33 (neg2 b82) b88
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d14271 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 78 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b70 : ¬ v 70 := u5x0 (d14269 v h) b29 b78 b33 b34
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b55 : ¬ v 55 := u6x3 (d12758 v h) b33 b40 b70 b34 b42
  have b85 : ¬ v 85 := u5x0 h.g18.c3355 b29 b33 b34 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b91 : v 91 := u4x0 (d11710 v h) (neg2 b64) b29 b84
  have b63 : v 63 := u5x3 h.g22.c3997 (neg2 b91) b42 b40 b70
  have b82 : v 82 := u7x1 (d10079 v h) (neg2 b63) b49 b48 b42 (neg2 b7) (neg2 b6)
  have b69 : v 69 := u4x3 h.g17.c3268 (neg2 b82) b33 b62
  have b4 : v 4 := u9x0 (d14270 v h) (neg2 b82) b77 b84 b85 (neg2 b64) b42 b78 b33
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u4x1 h.g1.c121 (neg2 b4) (neg2 b5) (neg2 b47)
  exact u4x4 h.g38.c7038 (neg2 b69) b39 b77 b46

theorem d14272 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 90 ∨ v 42 ∨ v 33 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : ¬ v 39 := fun z => rejected (Or.inl z)
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b60 : v 60 := u4x2 h.g20.c3621 b39 b40 b42
  have b74 : ¬ v 74 := u5x0 h.g20.c3729 b39 b40 b61 b42
  have b26 : v 26 := u5x1 h.g40.c7297 (neg2 b60) b33 b40 b90
  have b28 : v 28 := u4x0 h.g46.c8145 b74 b42 b49
  exact u4x4 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7) (neg2 b28)

theorem d14273 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 78 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b32 : ¬ v 32 := u3x0 (d13230 v h) (neg2 b39) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g0.c101 (neg2 b39) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  exact u4x4 h.g35.c6456 b4 b32 b78 b46

theorem d14274 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b29 : v 29 := u4x0 (d14271 v h) b78 b33 b34
  have b39 : ¬ v 39 := u5x0 (d14273 v h) (neg2 b29) (neg2 b6) b78 (neg2 b43)
  have b90 : v 90 := u5x1 (d14272 v h) b39 b42 b33 b40
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b84 : v 84 := u5x3 h.g45.c8048 (neg2 b70) b48 b34 (neg2 b90)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b77 : ¬ v 77 := u7x0 (d14206 v h) b68 b49 b89 (neg2 b84) b42 b40
  have b32 : v 32 := u4x2 h.g36.c6676 (neg2 b55) b39 b89
  exact u5x5 (d12776 v h) (neg2 b32) b77 (neg2 b43) (neg2 b70) (neg2 b29)

theorem d14275 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 6 ∨ v 42 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b78 : v 78 := u3x0 (d14274 v h) b33 b34
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b35 : v 35 := u4x3 h.g18.c3492 (neg2 b90) b34 b33
  have b84 : v 84 := u5x3 h.g45.c8048 (neg2 b70) b48 b34 (neg2 b90)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b62 : ¬ v 62 := u4x2 h.g21.c3759 (neg2 b75) b40 b42
  have b82 : ¬ v 82 := u11x3 (d12500 v h) (neg2 b75) (neg2 b7) b68 b56 b40 (neg2 b5) (neg2 b6) b33 b62 b42
  have b63 : ¬ v 63 := u7x0 (d10079 v h) b82 b49 b48 b42 (neg2 b7) (neg2 b6)
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b29 : v 29 := u5x1 h.g16.c3166 (neg2 b78) b33 b34 b69
  have b19 : v 19 := u7x0 (d12486 v h) (neg2 b84) (neg2 b29) b69 (neg2 b78) b62 (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  exact u4x4 h.g12.c2340 (neg2 b90) b20 b56 b21

theorem d14276 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 42 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u5x0 (d14275 v h) (neg2 b6) b42 b33 b34
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b39 : v 39 := u5x0 (d14272 v h) b90 b42 b33 b40
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b53 : v 53 := u4x1 h.g23.c4095 b46 b48 b49
  have b81 : ¬ v 81 := u5x0 h.g25.c4386 b46 b55 b62 b49
  have b28 : v 28 := u5x1 h.g47.c8253 (neg2 b53) b75 b42 b49
  have b27 : v 27 := u4x0 h.g43.c7671 b34 b81 b48
  exact u4x4 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7) (neg2 b28)

theorem d14277 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 42 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b6 : ¬ v 6 := u4x0 (d14276 v h) b42 b33 b34
  have b78 : v 78 := u3x0 (d14274 v h) b33 b34
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b39 : v 39 := u5x0 (d14272 v h) b90 b42 b33 b40
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b46 : ¬ v 46 := u3x0 (d13260 v h) (neg2 b39) (neg2 b43)
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b64 : ¬ v 64 := u4x1 (d11675 v h) (neg2 b78) b55 b6
  have b53 : v 53 := u4x1 h.g23.c4095 b46 b48 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b28 : v 28 := u5x1 h.g47.c8253 (neg2 b53) b75 b42 b49
  have b22 : v 22 := u5x1 h.g28.c4657 (neg2 b53) b75 (neg2 b78) b89
  have b35 : v 35 := u5x1 h.g19.c3517 (neg2 b91) b33 b34 b70
  exact u4x4 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b28) (neg2 b35)

theorem d14278 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b6 : ¬ v 6 := u4x0 (d14276 v h) b42 b33 b34
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b90 : v 90 := u4x0 (d14277 v h) b42 b33 b34
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b84 : v 84 := u5x3 h.g45.c8048 (neg2 b70) b48 b34 (neg2 b90)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b77 : ¬ v 77 := u7x0 (d14206 v h) b68 b49 b89 (neg2 b84) b42 b40
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b61 : v 61 := u5x3 h.g21.c3745 (neg2 b75) b40 (neg2 b55) b68
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b32 : ¬ v 32 := u5x0 (d12776 v h) b77 (neg2 b43) (neg2 b70) (neg2 b29)
  have b46 : v 46 := u4x3 h.g36.c6834 (neg2 b61) b32 b83
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  exact u3x3 (d13260 v h) (neg2 b46) (neg2 b39) (neg2 b43)

theorem d14279 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b42 : v 42 := u3x0 (d14278 v h) b33 b34
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b35 : v 35 := u4x3 h.g18.c3492 (neg2 b90) b34 b33
  have b84 : v 84 := u5x3 h.g45.c8048 (neg2 b70) b48 b34 (neg2 b90)
  have b29 : ¬ v 29 := u3x2 (d13256 v h) (neg2 b35) (neg2 b42)
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  exact u4x4 h.g8.c1043 (neg2 b90) b6 b56 (neg2 b64)

theorem d14280 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b90 : ¬ v 90 := u3x0 (d14279 v h) b33 b34
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b42 : v 42 := u3x0 (d14278 v h) b33 b34
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u3x0 (d14274 v h) b33 b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b50 : ¬ v 50 := u4x3 (d11537 v h) b89 (neg2 b78) b29
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3059 b29 b33 b34
  have b35 : v 35 := u5x4 h.g16.c3162 (neg2 b78) b29 b33 b62
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b91 : v 91 := u5x3 (d13626 v h) b29 (neg2 b78) b34 b50
  have b84 : v 84 := u5x3 h.g44.c7887 (neg2 b64) b6 b34 b48
  have b85 : ¬ v 85 := u4x2 (d11713 v h) (neg2 b64) (neg2 b78) b29
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b71 : ¬ v 71 := u4x0 (d11659 v h) b54 b68 b6
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b63 : ¬ v 63 := u5x0 h.g49.c8518 b49 b76 (neg2 b84) b90
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b28 : v 28 := u4x1 h.g15.c3009 (neg2 b91) b56 b63
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u4x4 h.g12.c2411 b22 b26 b27 (neg2 b67)

theorem d14281 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b78 : v 78 := u3x0 (d14274 v h) b33 b34
  have b42 : v 42 := u3x0 (d14278 v h) b33 b34
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b29 : v 29 := u3x0 (d14280 v h) b33 b34
  have b35 : ¬ v 35 := u3x0 (d13256 v h) (neg2 b42) (neg2 b29)
  have b82 : ¬ v 82 := u4x3 (d14168 v h) (neg2 b29) (neg2 b42) b33
  have b50 : ¬ v 50 := u5x0 h.g43.c7698 b6 b34 b82 b48
  have b76 : v 76 := u9x5 (d12918 v h) (neg2 b41) b50 (neg2 b78) b49 b82 b48 (neg2 b42) (neg2 b29)
  exact u5x5 (d12931 v h) b49 b82 (neg2 b76) b48 b35

theorem d14282 (v : Nat → Prop) (h : Inputs v) : v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected z
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b43 : v 43 := u2x0 (d14268 v h) b34
  have b40 : ¬ v 40 := u3x0 (d13243 v h) (neg2 b43) (neg2 b47)
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b33 : v 33 := u2x0 (d14281 v h) b34
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u4x1 h.g15.c3051 b29 b34 b35
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b82 : v 82 := u4x2 (d11716 v h) b89 (neg2 b50) b29
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b42 : ¬ v 42 := u4x3 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7)
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b21 : v 21 := u4x0 h.g46.c8136 b35 b42 b49
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b69 : v 69 := u4x3 (d13990 v h) (neg2 b82) (neg2 b21) b62
  exact u4x4 h.g41.c7522 (neg2 b69) b40 b77 b91

theorem d14283 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected z)
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  exact u3x3 (d13238 v h) (neg2 b41) (neg2 b34) (neg2 b29)

theorem d14284 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b78 : ¬ v 78 := u5x0 h.g16.c3144 b29 b55 b62 b35
  have b91 : ¬ v 91 := u4x0 h.g22.c3999 b42 b40 b63
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b68 : ¬ v 68 := u4x0 h.g31.c5077 b29 b84 b91
  exact u4x4 (d11659 v h) (neg2 b71) b54 b68 b6

theorem d14285 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 90 ∨ v 63 ∨ v 68 ∨ v 84 ∨ ¬ v 71 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b50 : ¬ v 50 := u4x2 (d11683 v h) (neg2 b71) b68 b6
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b70 : v 70 := u5x4 h.g8.c1036 (neg2 b90) b6 b56 b63
  have b19 : ¬ v 19 := u6x0 (d13892 v h) (neg2 b90) (neg2 b33) b56 (neg2 b5) (neg2 b34)
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b21 : v 21 := u4x1 h.g11.c2001 (neg2 b77) b19 b61
  have b15 : v 15 := u5x1 h.g10.c1837 (neg2 b71) b19 b61 b68
  exact u3x3 (d13234 v h) (neg2 b15) (neg2 b21) (neg2 b42)

theorem d14286 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 85 ∨ v 78 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b4 : ¬ v 4 := u7x0 (d10929 v h) (neg2 b47) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b5)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d14287 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 68 ∨ v 84 ∨ v 78 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b50 : ¬ v 50 := u4x2 (d11683 v h) (neg2 b71) b68 b6
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b85 : ¬ v 85 := u5x0 h.g17.c3342 b29 (neg2 b54) b63 b35
  have b56 : ¬ v 56 := u4x0 (d14286 v h) b85 b78 (neg2 b33)
  have b90 : ¬ v 90 := u7x1 (d14285 v h) b56 b63 b68 b84 (neg2 b71) (neg2 b33)
  have b83 : v 83 := u4x0 (d11624 v h) (neg2 b57) b29 b90
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b38 : v 38 := u4x1 h.g33.c6010 (neg2 b55) b75 b89
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d14288 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 84 ∨ v 78 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b50 : ¬ v 50 := u4x2 (d11683 v h) (neg2 b71) b68 b6
  have b61 : ¬ v 61 := u4x2 h.g15.c3039 b29 b50 b35
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b63 : v 63 := u5x0 (d14287 v h) b68 b84 b78 (neg2 b33)
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b38 : v 38 := u4x1 h.g33.c6010 (neg2 b55) b75 b89
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b45 : ¬ v 45 := u3x0 (d13248 v h) (neg2 b38) (neg2 b43)
  exact u4x4 h.g33.c5808 b3 b31 b78 b45

theorem d14289 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 85 ∨ v 78 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  exact u4x4 h.g33.c5806 b3 b31 b78 b85

theorem d14290 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 78 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b68 : v 68 := u4x0 (d14288 v h) b84 b78 (neg2 b33)
  have b91 : v 91 := u4x3 h.g31.c5077 (neg2 b68) b29 b84
  have b85 : ¬ v 85 := u5x4 h.g31.c5069 (neg2 b68) b29 (neg2 b71) b84
  have b56 : ¬ v 56 := u4x0 (d14286 v h) b85 b78 (neg2 b33)
  have b63 : v 63 := u4x3 h.g18.c3495 (neg2 b91) b35 b56
  have b83 : v 83 := u4x3 h.g49.c8517 (neg2 b63) b49 b76
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b38 : ¬ v 38 := u4x0 (d14289 v h) b85 b78 (neg2 b42)
  have b31 : v 31 := u4x2 h.g33.c6028 (neg2 b55) b38 b89
  have b45 : v 45 := u4x1 h.g34.c6228 (neg2 b63) b76 b38
  exact u4x4 h.g3.c412 (neg2 b31) (neg2 b45) (neg2 b33) (neg2 b47)

theorem d14291 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b84 : v 84 := u3x0 (d14290 v h) b78 (neg2 b33)
  have b54 : ¬ v 54 := u4x0 h.g47.c8293 b35 (neg2 b84) b89
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  exact u4x4 h.g12.c2410 b22 b26 b27 b64

theorem d14292 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b78 : v 78 := u2x0 (d14291 v h) (neg2 b33)
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b63 : ¬ v 63 := u4x0 h.g49.c8538 b49 b35 (neg2 b84)
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b69 : ¬ v 69 := u4x0 h.g41.c7522 b40 b77 b91
  exact u5x5 h.g13.c2680 (neg2 b78) b22 b26 b27 b69

theorem d14293 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected z)
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b48 : ¬ v 48 := u4x3 h.g3.c418 (neg2 b33) (neg2 b47) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b7)
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b42 : v 42 := u2x0 (d14284 v h) (neg2 b33)
  have b78 : v 78 := u2x0 (d14291 v h) (neg2 b33)
  have b43 : v 43 := u4x2 (d10388 v h) (neg2 b78) b35 b29
  have b50 : ¬ v 50 := u4x3 (d11537 v h) b89 (neg2 b78) b29
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b57 : v 57 := u4x2 h.g15.c3036 b29 b50 b35
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b85 : ¬ v 85 := u4x2 (d11647 v h) (neg2 b57) b76 (neg2 b78)
  have b90 : v 90 := u4x3 (d11641 v h) b76 (neg2 b57) (neg2 b78)
  have b84 : ¬ v 84 := u2x0 (d14292 v h) (neg2 b33)
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b4 : ¬ v 4 := u7x0 (d10929 v h) (neg2 b47) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b5)
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  exact u4x4 h.g35.c6460 b4 b32 b39 b85

theorem d14294 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 85 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b45 : v 45 := u4x0 h.g23.c4077 (neg2 b56) b48 b49
  have b39 : ¬ v 39 := u3x1 (d13260 v h) (neg2 b46) (neg2 b43)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b38 : ¬ v 38 := u3x1 (d13248 v h) (neg2 b45) (neg2 b43)
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  exact u7x7 (d13630 v h) b85 b3 b38 b4 b39 (neg2 b45) (neg2 b46)

theorem d14295 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b43 : v 43 := u4x2 (d10388 v h) (neg2 b78) b35 b29
  have b54 : ¬ v 54 := u4x0 h.g28.c4702 b29 (neg2 b78) b89
  have b90 : v 90 := u4x2 (d11718 v h) (neg2 b57) (neg2 b78) b29
  have b85 : ¬ v 85 := u4x3 (d11535 v h) (neg2 b57) (neg2 b78) b29
  have b48 : ¬ v 48 := u3x2 (d13258 v h) (neg2 b41) (neg2 b43)
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b56 : ¬ v 56 := u3x0 (d14294 v h) b85 (neg2 b43)
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b83 : ¬ v 83 := u4x3 h.g45.c8034 (neg2 b70) b48 b77
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b28 : v 28 := u4x0 h.g46.c8160 b35 (neg2 b84) b49
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b22 : ¬ v 22 := u3x0 (d13257 v h) (neg2 b28) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  exact u5x5 h.g13.c2680 (neg2 b78) b22 b26 b27 b69

theorem d14296 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 43 ∨ v 38 ∨ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b78 : ¬ v 78 := u2x0 (d14295 v h) (neg2 b42)
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b54 : v 54 := u7x0 (d14229 v h) (neg2 b71) (neg2 b70) (neg2 b42) b35 b48 b6
  have b84 : ¬ v 84 := u4x2 h.g47.c8295 (neg2 b54) b35 b49
  have b82 : v 82 := u4x2 h.g28.c4699 (neg2 b54) b29 b89
  have b31 : v 31 := u4x1 h.g33.c6001 (neg2 b54) b38 b89
  have b39 : ¬ v 39 := u5x0 (d14235 v h) (neg2 b43) (neg2 b70) b84 (neg2 b34)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  have b32 : v 32 := u4x1 h.g36.c6649 (neg2 b54) b39 b89
  have b46 : v 46 := u4x3 h.g37.c6849 (neg2 b62) b39 b76
  have b45 : v 45 := u4x3 h.g34.c6201 (neg2 b62) b38 b76
  exact u4x4 h.g3.c411 (neg2 b31) (neg2 b45) (neg2 b32) (neg2 b46)

theorem d14297 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 38 ∨ v 56 ∨ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b38 : ¬ v 38 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b78 : ¬ v 78 := u2x0 (d14295 v h) (neg2 b42)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b4 : v 4 := u12x0 (d10701 v h) b56 (neg2 b57) b35 b33 b90 b40 (neg2 b7) b76 b6 (neg2 b5) b70
  have b83 : v 83 := u4x0 (d11624 v h) (neg2 b57) b29 b90
  have b82 : ¬ v 82 := u5x2 (d13844 v h) b33 b90 b35 b40
  have b63 : ¬ v 63 := u7x4 (d10702 v h) (neg2 b4) b90 (neg2 b7) b76 (neg2 b42) (neg2 b5)
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b75 : v 75 := u5x2 h.g33.c6004 (neg2 b55) b38 b82 b89
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  exact u6x6 (d9471 v h) b33 b91 b40 b90 (neg2 b75) (neg2 b55)

theorem d14298 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 56 ∨ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b70 : v 70 := u5x0 (d14297 v h) b38 b56 b48 (neg2 b42)
  have b43 : v 43 := u6x0 (d14228 v h) (neg2 b70) b35 b48 b6 b29
  exact u5x5 (d14296 v h) (neg2 b70) (neg2 b43) b38 b48 (neg2 b42)

theorem d14299 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b78 : ¬ v 78 := u2x0 (d14295 v h) (neg2 b42)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b38 : v 38 := u4x0 (d14298 v h) b56 b48 (neg2 b42)
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b85 : v 85 := u4x1 (d14289 v h) (neg2 b38) b78 (neg2 b42)
  have b45 : v 45 := u4x3 h.g33.c5808 b3 b31 b78
  have b70 : v 70 := u4x2 (d11566 v h) b56 b6 (neg2 b85)
  have b43 : ¬ v 43 := u3x2 (d13248 v h) (neg2 b45) (neg2 b38)
  exact u6x6 (d14228 v h) b43 (neg2 b70) b35 b48 b6 b29

theorem d14300 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b56 : v 56 := u3x0 (d14299 v h) b48 (neg2 b42)
  have b83 : ¬ v 83 := u4x0 h.g26.c4455 b48 (neg2 b56) b49
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b85 : v 85 := u3x1 (d14294 v h) (neg2 b56) (neg2 b43)
  exact u4x4 (d11623 v h) b83 (neg2 b57) (neg2 b85) b29

theorem d14301 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected z)
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g15.c3054 b29 b33 b35
  have b48 : v 48 := u2x0 (d14300 v h) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b83 : v 83 := u4x0 (d11543 v h) (neg2 b57) b29 b43
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b85 : ¬ v 85 := u6x3 (d11351 v h) b29 b43 b49 b35 (neg2 b70)
  have b71 : v 71 := u4x1 h.g42.c7573 b6 (neg2 b83) b85
  have b54 : ¬ v 54 := u4x0 h.g47.c8293 b35 (neg2 b84) b89
  exact u7x7 (d10898 v h) b54 (neg2 b71) b33 b29 b6 b43 b49

theorem d14302 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected z)
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : ¬ v 43 := u3x1 (d13258 v h) (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b78 : ¬ v 78 := u4x3 h.g31.c5136 (neg2 b70) b43 b29
  have b84 : v 84 := u4x3 h.g31.c5133 (neg2 b70) b43 b29
  have b62 : ¬ v 62 := u7x0 (d10338 v h) b33 b49 b78 b40 b42 b6
  have b55 : v 55 := u5x2 h.g26.c4466 (neg2 b84) b49 b62 (neg2 b70)
  have b56 : ¬ v 56 := u4x2 h.g26.c4476 (neg2 b84) b49 b62
  have b75 : v 75 := u4x2 h.g47.c8305 (neg2 b55) b42 b89
  have b90 : v 90 := u5x1 (d10938 v h) b40 b33 (neg2 b75) b42
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  exact u4x4 h.g15.c3055 b29 b33 (neg2 b61) b64

theorem d14303 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 43 ∨ v 85 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b55 : v 55 := u4x2 h.g26.c4446 (neg2 b83) b48 b49
  have b77 : ¬ v 77 := u4x2 h.g47.c8314 (neg2 b55) b42 b89
  have b35 : v 35 := u4x2 h.g47.c8323 (neg2 b55) b42 b89
  have b70 : ¬ v 70 := u4x0 h.g45.c8034 b48 b77 (neg2 b83)
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  have b76 : ¬ v 76 := u4x1 h.g42.c7579 b6 b78 b85
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b62 : ¬ v 62 := u4x0 h.g48.c8494 b42 b76 b90
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  exact u4x4 h.g17.c3269 (neg2 b82) b33 b62 (neg2 b68)

theorem d14304 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 85 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  have b83 : ¬ v 83 := u4x0 (d14303 v h) b43 b85 b56
  have b57 : ¬ v 57 := u4x1 (d11543 v h) b83 b29 b43
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b71 : ¬ v 71 := u4x0 (d11729 v h) (neg2 b64) (neg2 b50) b6
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d14305 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 40 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr z))
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b35 : v 35 := u4x3 h.g15.c3054 b29 b33 b57
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b6 : ¬ v 6 := u4x0 h.g0.c84 (neg2 b34) (neg2 b7) (neg2 b35)
  have b90 : ¬ v 90 := u4x0 h.g8.c1043 b6 b56 (neg2 b64)
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  exact u5x5 h.g44.c7869 (neg2 b64) b6 b77 b84 b48

theorem d14306 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 57 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr z))
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b75 : ¬ v 75 := u5x3 (d10938 v h) b40 b90 b33 b42
  have b83 : v 83 := u4x0 (d11624 v h) (neg2 b57) b29 b90
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  exact u4x4 h.g26.c4446 (neg2 b83) b48 b55 b49

theorem d14307 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 40 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr z))
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b57 : v 57 := u3x0 (d14305 v h) b40 b56
  have b90 : v 90 := u3x0 (d14306 v h) (neg2 b57) b40
  have b64 : ¬ v 64 := u4x3 h.g8.c1043 (neg2 b90) b6 b56
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b55 : ¬ v 55 := u4x0 h.g47.c8305 b42 b75 b89
  have b84 : v 84 := u4x3 h.g45.c8031 (neg2 b70) b48 b77
  exact u4x4 h.g26.c4473 (neg2 b84) b49 b55 b48

theorem d14308 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr z)
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b7 : v 7 := u1x0 (d13518 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b34 : v 34 := u1x0 (d14282 v h) 
  have b57 : v 57 := u3x0 (d14305 v h) b40 b56
  have b90 : v 90 := u3x0 (d14306 v h) (neg2 b57) b40
  have b6 : v 6 := u3x0 (d14307 v h) b40 b56
  have b35 : ¬ v 35 := u4x3 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b7)
  have b61 : ¬ v 61 := u4x2 h.g15.c3057 b29 b33 b35
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b84 : ¬ v 84 := u4x0 h.g26.c4473 b49 b55 b48
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b70 : ¬ v 70 := u4x0 h.g45.c8031 b48 b77 b84
  exact u5x5 h.g15.c2998 (neg2 b90) b27 b26 b63 b70

theorem d14309 (v : Nat → Prop) (h : Inputs v) : v 56 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected z
  have b47 : v 47 := u1x0 (d13808 v h) 
  have b41 : v 41 := u1x0 (d14068 v h) 
  have b5 : v 5 := u1x0 (d14213 v h) 
  have b89 : ¬ v 89 := u1x0 (d14249 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b42 : ¬ v 42 := u1x0 (d14301 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b40 : v 40 := u2x0 (d14308 v h) b56
  have b43 : ¬ v 43 := u3x1 (d13243 v h) (neg2 b40) (neg2 b47)
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b50 : v 50 := u4x1 h.g23.c4014 b43 b48 b49
  have b85 : v 85 := u3x1 (d14304 v h) b43 b56
  have b82 : v 82 := u4x2 (d11540 v h) b29 (neg2 b50) b43
  have b78 : ¬ v 78 := u4x1 (d11537 v h) b89 b29 (neg2 b50)
  have b70 : v 70 := u4x2 (d11566 v h) b56 b6 (neg2 b85)
  have b84 : v 84 := u5x3 h.g31.c5132 (neg2 b70) b43 b29 (neg2 b85)
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b62 : ¬ v 62 := u5x0 h.g48.c8493 b42 b76 (neg2 b84) b49
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  exact u4x4 h.g17.c3269 (neg2 b82) b33 b62 (neg2 b68)

theorem d14312 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected z)
  have b56 : v 56 := u1x0 (d14309 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  exact u4x4 h.g26.c4455 (neg2 b83) b48 (neg2 b56) b49

theorem d14313 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected z)
  have b56 : v 56 := u1x0 (d14309 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  exact u4x4 h.g26.c4482 (neg2 b84) b49 (neg2 b56) b48

theorem d14314 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected z)
  have b56 : v 56 := u1x0 (d14309 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  exact u4x4 h.g25.c4293 (neg2 b77) b49 (neg2 b56) b48

theorem d14315 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected z)
  have b56 : v 56 := u1x0 (d14309 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  exact u4x4 h.g25.c4266 (neg2 b76) b48 (neg2 b56) b49

theorem d14319 (v : Nat → Prop) (h : Inputs v) : v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected z
  have b56 : v 56 := u1x0 (d14309 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  exact u4x4 h.g23.c4023 b43 (neg2 b56) b48 b49

theorem d14320 (v : Nat → Prop) (h : Inputs v) : v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected z
  have b56 : v 56 := u1x0 (d14309 v h) 
  have b43 : v 43 := u1x0 (d14319 v h) 
  exact u3x3 (d14294 v h) (neg2 b56) b85 (neg2 b43)

theorem d14322 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected z)
  have b83 : ¬ v 83 := u1x0 (d14312 v h) 
  have b76 : ¬ v 76 := u1x0 (d14315 v h) 
  have b49 : ¬ v 49 := u1x0 (d14214 v h) 
  exact u4x4 h.g49.c8517 (neg2 b63) b49 b76 b83

theorem d14325 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected z)
  have b84 : ¬ v 84 := u1x0 (d14313 v h) 
  have b77 : ¬ v 77 := u1x0 (d14314 v h) 
  have b48 : ¬ v 48 := u1x0 (d14302 v h) 
  exact u4x4 h.g45.c8031 (neg2 b70) b48 b77 b84

theorem d14336 (v : Nat → Prop) (h : Inputs v) : False := by
  have b85 : v 85 := u1x0 (d14320 v h) 
  have b70 : ¬ v 70 := u1x0 (d14325 v h) 
  have b29 : ¬ v 29 := u1x0 (d14283 v h) 
  have b33 : ¬ v 33 := u1x0 (d14293 v h) 
  have b63 : ¬ v 63 := u1x0 (d14322 v h) 
  exact u5x5 h.g18.c3349 (neg2 b85) b29 b33 b63 b70

theorem propositionalConflict (v : Nat → Prop) (h : Inputs v) : False := d14336 v h
end Cached8101.SevenCore
