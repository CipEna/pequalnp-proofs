import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup10

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11912 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 29 ∨ ¬ v 70 ∨ v 62 ∨ v 35 ∨ v 48 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x2 h.g42.c7581 b6 (neg2 b76) b48
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  exact u5x5 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62 b35

theorem d11913 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 64 ∨ v 35 ∨ v 40 ∨ v 5 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b47 : v 47 := u7x0 (d11911 v h) (neg2 b57) b40 b5 b48 b6 b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b70 : v 70 := u5x4 (d10605 v h) b6 (neg2 b71) b36 b5
  have b43 : v 43 := u4x2 (d11633 v h) (neg2 b71) (neg2 b57) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b76 : ¬ v 76 := u7x0 (d11912 v h) b29 (neg2 b70) b62 b35 b48 b6
  have b89 : ¬ v 89 := u5x4 h.g39.c7199 (neg2 b57) b5 b76 b40
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b50 : ¬ v 50 := u4x1 (d11732 v h) (neg2 b71) b89 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x0 h.g2.c294 (neg2 b41) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1762 b15 b19 b20 b64

theorem d11914 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 35 ∨ v 40 ∨ v 5 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b71 : ¬ v 71 := u11x0 (d11913 v h) b64 b35 b40 b5 b48 (neg2 b33) b6 (neg2 b49) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b69 : v 69 := u4x2 (d11576 v h) b62 (neg2 b78) b5
  have b70 : v 70 := u4x3 (d11658 v h) (neg2 b57) b5 (neg2 b85)
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b77 : v 77 := u5x2 h.g31.c5090 (neg2 b69) b36 (neg2 b78) (neg2 b85)
  have b54 : v 54 := u4x2 h.g25.c4256 (neg2 b76) b48 (neg2 b70)
  have b84 : v 84 := u4x3 h.g45.c8040 (neg2 b70) b48 (neg2 b76)
  exact u5x5 h.g47.c8284 (neg2 b54) b35 (neg2 b77) (neg2 b84) b89

theorem d11915 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 5 ∨ v 48 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b78 : ¬ v 78 := u4x0 (d11677 v h) (neg2 b64) b5 b6
  have b71 : ¬ v 71 := u4x0 (d11735 v h) (neg2 b64) b5 b6
  exact u4x4 h.g42.c7572 b6 b71 b78 b48

theorem d11916 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 5 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b35 : ¬ v 35 := u8x0 (d11910 v h) b40 b5 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  exact u10x10 (d11914 v h) b64 b35 b40 b5 b48 (neg2 b33) b6 (neg2 b49) (neg2 b42) b36

theorem d11917 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b40 : v 40 := u8x0 (d11916 v h) b5 b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b70 : v 70 := u5x4 (d10605 v h) b6 (neg2 b71) b36 b5
  have b75 : v 75 := u5x2 h.g43.c7686 (neg2 b50) b6 b41 b48
  exact u4x4 h.g24.c4247 (neg2 b75) b47 b48 (neg2 b70)

theorem d11918 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b35 : ¬ v 35 := u4x2 h.g3.c398 (neg2 b33) (neg2 b40) (neg2 b42)
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b50 : ¬ v 50 := u4x0 (d11701 v h) (neg2 b71) b6 b7
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b77 : v 77 := u5x2 h.g44.c7875 (neg2 b64) b6 b41 b48
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  exact u5x5 h.g47.c8282 (neg2 b54) b35 (neg2 b77) b82 (neg2 b91)

theorem d11919 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 47 ∨ ¬ v 71 ∨ ¬ v 64 ∨ v 40 ∨ ¬ v 5 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b76 : ¬ v 76 := u4x1 h.g42.c7587 b6 b41 b48
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b77 : v 77 := u5x2 h.g44.c7875 (neg2 b64) b6 b41 b48
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b35 : v 35 := u4x1 h.g19.c3504 (neg2 b91) (neg2 b54) b63
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  exact u7x7 (d10212 v h) (neg2 b77) b62 b85 b69 b6 b29 b7

theorem d11920 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 71 ∨ ¬ v 64 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b41 : v 41 := u11x0 (d11919 v h) b47 (neg2 b71) (neg2 b64) b40 (neg2 b5) b48 (neg2 b33) b6 (neg2 b49) b36
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x2 h.g47.c8294 (neg2 b54) b35 (neg2 b91)
  have b82 : v 82 := u4x2 h.g47.c8291 (neg2 b54) b35 (neg2 b91)
  have b63 : v 63 := u4x3 h.g19.c3504 (neg2 b91) b35 (neg2 b54)
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  exact u4x4 h.g40.c7359 (neg2 b63) b47 b76 (neg2 b82)

theorem d11921 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 64 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b47 : v 47 := u9x0 (d11920 v h) (neg2 b71) (neg2 b64) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b35 : ¬ v 35 := u4x2 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b89 : v 89 := u6x0 (d10777 v h) b7 b6 b29 b36 b85
  have b62 : v 62 := u5x3 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b35
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  exact u4x4 h.g40.c7334 (neg2 b62) b40 b76 (neg2 b89)

theorem d11922 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 76 ∨ v 7 ∨ ¬ v 47 ∨ v 83 ∨ v 40 ∨ ¬ v 33 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u4x3 h.g40.c7334 (neg2 b62) b40 b76
  have b85 : ¬ v 85 := u5x4 h.g29.c4898 (neg2 b62) b36 b76 b83
  have b43 : v 43 := u4x3 h.g29.c4905 (neg2 b62) b36 b76
  have b29 : v 29 := u6x3 (d10777 v h) b89 b7 b6 b36 b85
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d11923 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 54 ∨ v 7 ∨ ¬ v 47 ∨ v 50 ∨ v 35 ∨ ¬ v 78 ∨ v 83 ∨ v 40 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b62 : ¬ v 62 := u9x0 (d11922 v h) b76 b7 (neg2 b47) b83 b40 (neg2 b33) b6 b36
  have b29 : v 29 := u5x1 h.g16.c3153 (neg2 b78) (neg2 b54) b62 b35
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b57 : ¬ v 57 := u4x0 (d11640 v h) b76 b43 b36
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11924 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 7 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 78 ∨ v 83 ∨ ¬ v 64 ∨ v 40 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b50 : ¬ v 50 := u4x3 (d11676 v h) (neg2 b78) (neg2 b64) b6
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b76 : v 76 := u15x0 (d11923 v h) (neg2 b54) b7 (neg2 b47) b50 b35 (neg2 b78) b83 b40 b48 (neg2 b33) b6 (neg2 b49) (neg2 b34) b36
  have b84 : v 84 := u5x3 h.g44.c7878 (neg2 b64) b6 (neg2 b76) b48
  have b85 : v 85 := u4x3 h.g46.c8077 b7 b35 (neg2 b84)
  have b62 : v 62 := u4x3 h.g17.c3315 (neg2 b84) b35 (neg2 b54)
  have b89 : v 89 := u4x3 h.g47.c8293 (neg2 b54) b35 (neg2 b84)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  exact u5x5 h.g40.c7337 (neg2 b62) b40 (neg2 b75) b83 (neg2 b89)

theorem d11925 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 35 ∨ v 71 ∨ ¬ v 64 ∨ v 40 ∨ ¬ v 5 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b54 : ¬ v 54 := u14x0 (d11924 v h) b7 (neg2 b47) b35 (neg2 b78) b83 (neg2 b64) b40 b48 (neg2 b33) b6 (neg2 b49) (neg2 b34) b36
  have b77 : ¬ v 77 := u4x0 h.g5.c693 b7 b54 b6
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  exact u4x4 h.g45.c8060 b7 b71 (neg2 b84) (neg2 b91)

theorem d11926 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 7 ∨ v 71 ∨ ¬ v 64 ∨ v 48 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b84 : v 84 := u5x3 h.g44.c7869 (neg2 b64) b6 b77 b48
  exact u4x4 h.g45.c8060 b7 b71 (neg2 b84) (neg2 b91)

theorem d11927 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 54 ∨ v 7 ∨ v 47 ∨ ¬ v 55 ∨ v 35 ∨ v 40 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : v 85 := u4x3 h.g46.c8077 b7 b35 (neg2 b84)
  have b91 : ¬ v 91 := u4x3 h.g46.c8078 b7 b35 (neg2 b84)
  have b62 : v 62 := u4x3 h.g17.c3315 (neg2 b84) b35 (neg2 b54)
  have b70 : v 70 := u5x4 h.g21.c3829 (neg2 b85) b36 (neg2 b55) (neg2 b62)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  exact u5x5 h.g42.c7558 (neg2 b70) b47 (neg2 b75) b40 b91

theorem d11928 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 63 ∨ v 84 ∨ ¬ v 54 ∨ v 47 ∨ v 35 ∨ v 40 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b91 : ¬ v 91 := u4x0 h.g19.c3504 b35 (neg2 b54) b63
  have b70 : ¬ v 70 := u5x0 h.g42.c7552 b47 (neg2 b75) b84 b91
  have b69 : ¬ v 69 := u4x0 h.g41.c7533 b40 (neg2 b75) b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d11929 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 47 ∨ v 35 ∨ v 71 ∨ ¬ v 64 ∨ v 40 ∨ v 48 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b77 : v 77 := u7x0 (d11926 v h) b7 b71 (neg2 b64) b48 b6 b36
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b84 : ¬ v 84 := u8x0 (d11927 v h) (neg2 b54) b7 b47 (neg2 b55) b35 b40 b36
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  have b85 : ¬ v 85 := u6x5 (d8913 v h) b47 b40 (neg2 b55) b84 b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b75 : ¬ v 75 := u8x0 (d11928 v h) b63 b84 (neg2 b54) b47 b35 b40 b48
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b70 : v 70 := u4x3 h.g22.c3943 (neg2 b89) b40 b63
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b44 : v 44 := u4x0 h.g23.c4058 b47 b48 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b37 : ¬ v 37 := u4x0 h.g4.c431 (neg2 b44) (neg2 b42) (neg2 b49)
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  have b2 : v 2 := u4x0 h.g31.c5146 b71 b37 b85
  exact u4x4 h.g1.c113 (neg2 b2) (neg2 b44) (neg2 b4) (neg2 b46)

theorem d11930 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 54 ∨ v 47 ∨ v 35 ∨ v 71 ∨ ¬ v 64 ∨ v 40 ∨ v 48 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : v 7 := u11x0 (d11929 v h) b47 b35 b71 (neg2 b64) b40 b48 b6 (neg2 b49) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  have b85 : ¬ v 85 := u6x5 (d8913 v h) b47 b40 (neg2 b55) b84 b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b75 : ¬ v 75 := u8x0 (d11928 v h) b63 b84 (neg2 b54) b47 b35 b40 b48
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b70 : v 70 := u4x3 h.g22.c3943 (neg2 b89) b40 b63
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d11931 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 47 ∨ v 36 ∨ v 35 ∨ v 71 ∨ ¬ v 64 ∨ v 40 ∨ v 48 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b84 : v 84 := u12x0 (d11930 v h) (neg2 b54) b47 b35 b71 (neg2 b64) b40 b48 b6 (neg2 b49) (neg2 b42) b36
  have b62 : v 62 := u4x3 h.g17.c3315 (neg2 b84) b35 (neg2 b54)
  have b89 : v 89 := u4x3 h.g47.c8293 (neg2 b54) b35 (neg2 b84)
  have b61 : ¬ v 61 := u4x3 h.g17.c3318 (neg2 b84) b35 (neg2 b54)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  exact u5x5 h.g25.c4268 (neg2 b76) b48 b47 b61 (neg2 b70)

theorem d11932 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 7 ∨ v 47 ∨ ¬ v 55 ∨ v 71 ∨ v 48 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b85 : ¬ v 85 := u5x4 h.g28.c4709 (neg2 b55) b36 b75 b82
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d11933 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b71 : ¬ v 71 := u8x0 (d11921 v h) (neg2 b64) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b50 : ¬ v 50 := u4x3 (d11676 v h) (neg2 b78) (neg2 b64) b6
  have b47 : ¬ v 47 := u12x0 (d11925 v h) b35 b71 (neg2 b64) b40 (neg2 b5) b48 (neg2 b33) b6 (neg2 b49) (neg2 b34) b36
  have b7 : v 7 := u11x0 (d11929 v h) b47 b35 b71 (neg2 b64) b40 b48 b6 (neg2 b49) (neg2 b42) b36
  have b54 : ¬ v 54 := u11x0 (d11931 v h) b47 b36 b35 b71 (neg2 b64) b40 b48 b6 (neg2 b49) (neg2 b42)
  have b76 : ¬ v 76 := u4x0 h.g5.c665 b6 b54 (neg2 b64)
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b70 : ¬ v 70 := u9x0 (d11932 v h) (neg2 b7) b47 (neg2 b55) b71 b48 (neg2 b49) (neg2 b42) b36
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b29 : v 29 := u4x2 h.g28.c4732 (neg2 b55) b36 b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b15 : ¬ v 15 := u4x0 h.g2.c256 (neg2 b29) (neg2 b19) (neg2 b33)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g10.c1746 b15 b50 b20 b21

theorem d11934 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 47 ∨ ¬ v 78 ∨ v 64 ∨ v 40 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u4x0 h.g41.c7533 b40 (neg2 b75) b47
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b50 : ¬ v 50 := u4x3 (d11666 v h) b69 (neg2 b78) b6
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d11935 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 50 ∨ ¬ v 7 ∨ v 70 ∨ v 75 ∨ v 47 ∨ ¬ v 78 ∨ v 35 ∨ v 64 ∨ v 40 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b15 : v 15 := u4x0 h.g10.c1744 b50 b20 b64
  have b29 : ¬ v 29 := u4x1 h.g2.c256 (neg2 b15) (neg2 b19) (neg2 b33)
  have b54 : ¬ v 54 := u5x2 h.g16.c3153 (neg2 b78) b29 b62 b35
  have b55 : v 55 := u5x2 h.g16.c3144 (neg2 b78) b29 b62 b35
  have b76 : ¬ v 76 := u4x0 h.g11.c1962 b20 b54 b21
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  exact u4x4 h.g22.c3943 (neg2 b89) b40 b63 b70

theorem d11936 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 73 ∨ ¬ v 7 ∨ v 70 ∨ v 75 ∨ ¬ v 78 ∨ v 83 ∨ v 71 ∨ v 40 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : ¬ v 85 := u5x4 h.g28.c4712 (neg2 b55) b36 b75 (neg2 b78)
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b45 : v 45 := u4x1 h.g34.c6231 (neg2 b63) (neg2 b73) b83
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d11938 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 69 ∨ ¬ v 73 ∨ v 83 ∨ v 35 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b61 : v 61 := u5x3 h.g20.c3701 (neg2 b73) b38 b40 (neg2 b69)
  have b91 : v 91 := u4x3 h.g34.c6397 (neg2 b69) b38 (neg2 b73)
  exact u4x4 h.g48.c8480 (neg2 b61) b35 b83 (neg2 b91)

theorem d11939 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 7 ∨ v 70 ∨ v 75 ∨ v 47 ∨ v 71 ∨ v 62 ∨ ¬ v 41 ∨ v 40 ∨ v 48 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b55 : ¬ v 55 := u12x0 (d11936 v h) (neg2 b73) (neg2 b7) b70 b75 (neg2 b78) b83 b71 b40 (neg2 b49) (neg2 b42) b36
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b38 : v 38 := u6x0 (d11938 v h) (neg2 b69) (neg2 b73) b83 b35 b40
  have b45 : ¬ v 45 := u4x1 h.g4.c435 (neg2 b38) (neg2 b42) (neg2 b49)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b68 : v 68 := u5x4 h.g24.c4192 (neg2 b73) b45 b47 b48
  exact u4x4 h.g34.c6375 (neg2 b68) b31 b84 b45

theorem d11940 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 70 ∨ v 47 ∨ v 71 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b64 : ¬ v 64 := u7x0 (d11933 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b75 : ¬ v 75 := u8x0 (d11934 v h) b47 (neg2 b78) b64 b40 (neg2 b33) b6 (neg2 b34)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b73 : ¬ v 73 := u14x0 (d11939 v h) (neg2 b7) b70 b75 b47 b71 b62 (neg2 b41) b40 b48 b6 (neg2 b34) (neg2 b42) b36
  have b19 : v 19 := u4x0 h.g39.c7146 b73 b40 b47
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b50 : v 50 := u14x1 (d11935 v h) (neg2 b19) (neg2 b7) b70 b75 b47 (neg2 b78) b35 b64 b40 (neg2 b5) (neg2 b33) (neg2 b34) b36
  have b80 : v 80 := u4x2 h.g42.c7626 b20 b73 b48
  have b85 : ¬ v 85 := u4x2 (d11662 v h) (neg2 b50) b6 b70
  have b69 : v 69 := u4x2 (d11574 v h) b62 (neg2 b78) (neg2 b50)
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b3 : v 3 := u4x0 h.g33.c5791 b71 (neg2 b80) b85
  have b77 : v 77 := u4x2 h.g41.c7524 (neg2 b69) b40 b47
  have b59 : ¬ v 59 := u5x0 h.g48.c8416 b21 (neg2 b77) b83 b90
  have b38 : ¬ v 38 := u4x1 h.g0.c99 (neg2 b3) (neg2 b7) (neg2 b42)
  exact u4x4 h.g19.c3593 b38 b40 b59 (neg2 b69)

theorem d11941 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 47 ∨ v 71 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b64 : ¬ v 64 := u7x0 (d11933 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b75 : ¬ v 75 := u8x0 (d11934 v h) b47 (neg2 b78) b64 b40 (neg2 b33) b6 (neg2 b34)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b7 : ¬ v 7 := u10x0 (d11940 v h) b70 b47 b71 b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b91 : ¬ v 91 := u5x4 h.g48.c8372 (neg2 b57) b7 b35 b83
  have b90 : v 90 := u5x4 h.g48.c8371 (neg2 b57) b7 b35 b83
  have b85 : ¬ v 85 := u5x4 h.g28.c4712 (neg2 b55) b36 b75 (neg2 b78)
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b29 : v 29 := u5x2 h.g31.c5107 (neg2 b69) b36 (neg2 b78) b91
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b39 : ¬ v 39 := u4x1 h.g3.c395 (neg2 b32) (neg2 b34) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g36.c6687 (neg2 b56) b46 b75 b39

theorem d11942 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 71 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b64 : ¬ v 64 := u7x0 (d11933 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b75 : ¬ v 75 := u8x0 (d11934 v h) b47 (neg2 b78) b64 b40 (neg2 b33) b6 (neg2 b34)
  have b70 : v 70 := u9x0 (d11941 v h) b47 b71 b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b85 : ¬ v 85 := u4x2 (d11636 v h) b76 (neg2 b57) b36
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  have b7 : v 7 := u4x3 h.g8.c1044 (neg2 b90) b6 b56
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d11943 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b64 : ¬ v 64 := u7x0 (d11933 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b47 : v 47 := u8x0 (d11942 v h) b71 b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b91 : ¬ v 91 := u5x4 h.g48.c8372 (neg2 b57) b7 b35 b83
  have b90 : v 90 := u5x4 h.g48.c8371 (neg2 b57) b7 b35 b83
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b61 : ¬ v 61 := u4x2 h.g15.c3037 b29 b50 b64
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b69 : ¬ v 69 := u4x0 h.g31.c5110 b36 b29 b91
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d11944 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 43 ∨ v 85 ∨ ¬ v 71 ∨ v 35 ∨ v 62 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  exact u5x5 h.g16.c3153 (neg2 b78) b29 (neg2 b54) b62 b35

theorem d11945 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 75 ∨ v 47 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 57 ∨ v 48 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b83 : ¬ v 83 := u4x3 h.g44.c7845 (neg2 b56) b48 b75
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b91 : ¬ v 91 := u5x4 h.g48.c8372 (neg2 b57) b7 b35 b83
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  exact u4x4 h.g31.c5101 (neg2 b69) b36 (neg2 b71) b91

theorem d11946 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ v 75 ∨ v 47 ∨ ¬ v 90 ∨ ¬ v 71 ∨ v 35 ∨ v 40 ∨ v 48 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g26.c4436 (neg2 b82) b47 b48
  have b61 : v 61 := u5x3 h.g20.c3647 (neg2 b71) b36 b40 (neg2 b69)
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b83 : v 83 := u4x2 h.g48.c8480 (neg2 b61) b35 (neg2 b91)
  exact u4x4 h.g44.c7845 (neg2 b56) b48 b75 (neg2 b83)

theorem d11947 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 47 ∨ ¬ v 71 ∨ v 35 ∨ ¬ v 57 ∨ v 40 ∨ v 48 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b43 : v 43 := u4x2 (d11633 v h) (neg2 b71) (neg2 b57) b36
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : v 7 := u9x0 (d11945 v h) b75 b47 (neg2 b71) b35 (neg2 b57) b48 b6 b36
  have b82 : ¬ v 82 := u10x0 (d11946 v h) b75 b47 (neg2 b90) (neg2 b71) b35 b40 b48 b6 b36
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b70 : v 70 := u4x3 h.g8.c1042 (neg2 b90) b6 b56
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u7x0 (d11492 v h) b4 b39 (neg2 b46) (neg2 b45) b36 (neg2 b43)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d11948 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b5 : v 5 := u7x0 (d11917 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u7x0 (d11918 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b64 : ¬ v 64 := u7x0 (d11933 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b71 : v 71 := u7x0 (d11943 v h) b48 (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  have b43 : v 43 := u4x2 (d11633 v h) (neg2 b71) (neg2 b57) b36
  have b47 : ¬ v 47 := u10x0 (d11944 v h) (neg2 b43) b85 (neg2 b71) b35 b62 (neg2 b5) (neg2 b33) b6 (neg2 b49)
  have b75 : v 75 := u11x0 (d11947 v h) b47 (neg2 b71) b35 (neg2 b57) b40 b48 b6 (neg2 b49) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g42.c7560 b47 (neg2 b75) b40
  have b19 : v 19 := u4x0 h.g39.c7155 (neg2 b75) b40 b47
  have b26 : v 26 := u4x0 h.g39.c7182 (neg2 b75) b40 b47
  have b50 : ¬ v 50 := u4x2 h.g8.c1051 (neg2 b90) b6 b70
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d11949 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 47 ∨ v 41 ∨ v 35 ∨ v 40 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b76 : ¬ v 76 := u4x1 h.g42.c7585 b6 b41 b85
  have b63 : v 63 := u5x3 h.g19.c3503 (neg2 b91) b35 (neg2 b54) (neg2 b68)
  exact u4x4 h.g40.c7362 (neg2 b63) b47 b76 b40

theorem d11950 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b48 : v 48 := u6x0 (d11948 v h) (neg2 b33) b6 (neg2 b34) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g3.c418 (neg2 b33) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b71 : ¬ v 71 := u7x0 (d11949 v h) b47 b41 b35 b40 b6 b36
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b56 : v 56 := u4x1 (d11560 v h) (neg2 b64) (neg2 b85) b6
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  exact u4x4 h.g28.c4743 (neg2 b56) b43 b75 b36

theorem d11951 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 41 ∨ v 35 ∨ ¬ v 48 ∨ v 33 ∨ v 6 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b90 : ¬ v 90 := u4x3 h.g42.c7577 b6 b71 b41
  have b85 : v 85 := u4x3 h.g42.c7576 b6 b71 b41
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b56 : v 56 := u4x1 (d11560 v h) (neg2 b64) (neg2 b85) b6
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b43 : ¬ v 43 := u4x1 h.g3.c404 (neg2 b29) (neg2 b34) (neg2 b48)
  have b57 : v 57 := u4x2 h.g23.c4016 b43 (neg2 b56) (neg2 b70)
  have b76 : ¬ v 76 := u7x1 (d9064 v h) (neg2 b64) (neg2 b57) b41 b82 b35 b6
  exact u4x4 (d11640 v h) (neg2 b57) b76 b43 b36

theorem d11952 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b35 : ¬ v 35 := u4x2 h.g4.c420 (neg2 b34) (neg2 b48) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b71 : v 71 := u8x0 (d11951 v h) b41 b35 (neg2 b48) b33 b6 (neg2 b34) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b5 : v 5 := u4x2 (d11735 v h) (neg2 b71) (neg2 b64) b6
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b29 : ¬ v 29 := u4x0 h.g3.c404 (neg2 b43) (neg2 b34) (neg2 b48)
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  exact u6x6 (d10777 v h) b89 b7 b6 b29 b36 b85

theorem d11953 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 91 ∨ v 40 ∨ ¬ v 71 ∨ v 33 ∨ v 6 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b61 : ¬ v 61 := u4x3 h.g19.c3516 (neg2 b91) b35 b33
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b68 : v 68 := u5x4 h.g20.c3646 (neg2 b71) b36 b40 b61
  have b47 : v 47 := u4x1 h.g40.c7380 (neg2 b63) b33 b40
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  exact u4x4 (d11587 v h) b55 (neg2 b78) b6 b7

theorem d11954 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 40 ∨ ¬ v 71 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b35 : v 35 := u8x0 (d11953 v h) (neg2 b91) b40 (neg2 b71) b33 b6 (neg2 b49) b36
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  exact u4x4 h.g41.c7514 (neg2 b68) b33 b40 (neg2 b89)

theorem d11955 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 71 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b64 : ¬ v 64 := u7x0 (d11954 v h) b40 (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b91 : ¬ v 91 := u8x1 (d11953 v h) b35 b40 (neg2 b71) b33 b6 (neg2 b49) b36
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b61 : v 61 := u5x3 h.g20.c3646 (neg2 b71) b36 b40 b68
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d11956 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 35 ∨ v 64 ∨ v 47 ∨ ¬ v 40 ∨ ¬ v 71 ∨ v 48 ∨ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u4x3 (d11668 v h) (neg2 b71) b68 b6
  have b50 : ¬ v 50 := u4x2 (d11683 v h) (neg2 b71) b68 b6
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b57 : v 57 := u4x2 h.g19.c3520 b36 b50 b64
  exact u9x9 (d11945 v h) b7 b75 b47 (neg2 b71) b35 (neg2 b57) b48 b6 b36

theorem d11957 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 64 ∨ v 47 ∨ ¬ v 40 ∨ ¬ v 71 ∨ v 48 ∨ v 33 ∨ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b68 : v 68 := u10x0 (d11956 v h) b35 b64 b47 (neg2 b40) (neg2 b71) b48 b6 (neg2 b42) b36
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b70 : v 70 := u5x4 (d10605 v h) b6 (neg2 b71) b36 b5
  have b75 : v 75 := u5x2 h.g43.c7680 (neg2 b50) b6 b82 b48
  exact u4x4 h.g24.c4247 (neg2 b75) b47 b48 (neg2 b70)

theorem d11958 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 71 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b40 : v 40 := u6x0 (d11955 v h) (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b48 : ¬ v 48 := u5x0 (d11952 v h) b6 (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b35 : v 35 := u10x0 (d11957 v h) b64 b47 (neg2 b40) (neg2 b71) b48 b33 b6 (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b75 : v 75 := u5x2 h.g43.c7686 (neg2 b50) b6 b41 b48
  have b61 : ¬ v 61 := u4x2 h.g15.c3055 b29 b33 b64
  have b57 : v 57 := u4x2 h.g15.c3052 b29 b33 b64
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b7 : v 7 := u4x3 (d11615 v h) (neg2 b71) b61 (neg2 b50)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b5 : v 5 := u5x1 h.g8.c1021 (neg2 b89) (neg2 b50) (neg2 b57) b70
  exact u4x4 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7) (neg2 b42)

theorem d11959 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 71 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u6x0 (d11958 v h) (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b40 : v 40 := u6x0 (d11955 v h) (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11952 v h) b6 (neg2 b34) (neg2 b42) b36
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b56 : v 56 := u4x2 h.g8.c1071 (neg2 b91) b7 b6
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b77 : v 77 := u5x2 h.g44.c7875 (neg2 b64) b6 b41 b48
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  exact u5x5 h.g41.c7499 (neg2 b68) b33 (neg2 b75) b84 (neg2 b89)

theorem d11960 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b40 : v 40 := u6x0 (d11955 v h) (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b64 : v 64 := u6x0 (d11958 v h) (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b54 : v 54 := u4x1 (d11611 v h) (neg2 b71) (neg2 b64) b6
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b35 : ¬ v 35 := u6x0 (d11959 v h) (neg2 b71) b6 (neg2 b34) (neg2 b42) b36
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b82 : v 82 := u4x2 h.g47.c8291 (neg2 b54) b35 (neg2 b91)
  exact u4x4 h.g40.c7377 (neg2 b63) b47 b33 (neg2 b82)

theorem d11961 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 55 ∨ ¬ v 5 ∨ v 35 ∨ v 83 ∨ v 48 ∨ v 33 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b40 : v 40 := u5x3 h.g41.c7504 (neg2 b68) b33 (neg2 b75) b91
  have b84 : v 84 := u5x3 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b91
  have b85 : ¬ v 85 := u5x0 h.g21.c3826 b36 (neg2 b55) b63 b70
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  exact u4x4 h.g46.c8077 b7 b35 (neg2 b84) b85

theorem d11962 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 68 ∨ ¬ v 54 ∨ v 40 ∨ ¬ v 55 ∨ v 35 ∨ v 33 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b62 : ¬ v 62 := u4x2 h.g21.c3757 (neg2 b75) b40 b68
  exact u5x5 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b62 b35

theorem d11963 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 77 ∨ v 40 ∨ ¬ v 47 ∨ ¬ v 64 ∨ v 35 ∨ v 83 ∨ v 48 ∨ v 33 ∨ v 6 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  have b53 : ¬ v 53 := u4x2 h.g13.c2640 (neg2 b77) b28 b61
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b4 : v 4 := u4x0 h.g4.c503 b53 b6 (neg2 b64)
  exact u4x4 h.g1.c121 (neg2 b4) (neg2 b46) (neg2 b5) (neg2 b47)

theorem d11964 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 35 ∨ v 71 ∨ v 48 ∨ v 33 ∨ v 6 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b5 : v 5 := u4x1 (d11915 v h) (neg2 b64) b48 b6
  have b55 : v 55 := u4x2 (d11675 v h) (neg2 b78) (neg2 b64) b6
  have b47 : v 47 := u9x0 (d11961 v h) (neg2 b55) (neg2 b5) b35 b83 b48 b33 (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b77 : v 77 := u7x0 (d11926 v h) b7 b71 (neg2 b64) b48 b6 b36
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b89 : ¬ v 89 := u11x0 (d11963 v h) (neg2 b77) b40 (neg2 b47) (neg2 b64) b35 b83 b48 b33 b6 (neg2 b49)
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b84 : ¬ v 84 := u4x2 h.g47.c8293 (neg2 b54) b35 b89
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b68 : v 68 := u8x1 (d11962 v h) b89 (neg2 b54) b40 (neg2 b55) b35 b33 b36
  have b76 : ¬ v 76 := u5x2 h.g44.c7878 (neg2 b64) b6 b84 b48
  have b91 : v 91 := u5x4 h.g41.c7498 (neg2 b68) b33 (neg2 b75) b84
  have b62 : v 62 := u5x3 h.g17.c3261 (neg2 b82) b33 (neg2 b54) b35
  have b63 : v 63 := u5x3 h.g19.c3503 (neg2 b91) b35 (neg2 b54) (neg2 b68)
  have b46 : v 46 := u4x1 h.g37.c6870 (neg2 b63) b76 b83
  have b85 : ¬ v 85 := u5x4 h.g29.c4898 (neg2 b62) b36 b76 b83
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d11966 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 84 ∨ ¬ v 57 ∨ v 40 ∨ v 48 ∨ v 33 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  exact u4x4 h.g45.c8040 (neg2 b70) b48 (neg2 b76) b84

theorem d11967 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11952 v h) b6 (neg2 b34) (neg2 b42) b36
  have b71 : ¬ v 71 := u5x0 (d11960 v h) b6 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b64 : ¬ v 64 := u9x0 (d11964 v h) b35 b71 b48 b33 b6 (neg2 b49) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7572 b6 b71 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b29 : v 29 := u5x1 h.g16.c3162 (neg2 b78) b33 b62 b35
  have b5 : v 5 := u8x0 (d11966 v h) b84 (neg2 b57) b40 b48 b33 b6 b36
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b90 : v 90 := u5x4 h.g48.c8371 (neg2 b57) b7 b35 b83
  have b91 : ¬ v 91 := u5x4 h.g48.c8372 (neg2 b57) b7 b35 b83
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b56 : v 56 := u4x2 h.g8.c1044 (neg2 b90) b6 b7
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b38 : ¬ v 38 := u4x1 h.g3.c392 (neg2 b31) (neg2 b34) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d11969 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 47 ∨ v 64 ∨ v 35 ∨ v 48 ∨ v 33 ∨ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b50 : ¬ v 50 := u5x0 h.g43.c7680 b6 b75 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b57 : v 57 := u4x2 h.g19.c3520 b36 b50 b64
  have b90 : ¬ v 90 := u4x0 h.g8.c1042 b6 b56 b70
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d11970 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b33 : ¬ v 33 := u5x0 (d11950 v h) b6 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d11952 v h) b6 (neg2 b34) (neg2 b42) b36
  have b71 : ¬ v 71 := u5x0 (d11960 v h) b6 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g42.c7578 b6 b71 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7575 b6 b71 b48
  have b35 : ¬ v 35 := u4x2 h.g3.c399 (neg2 b34) (neg2 b41) (neg2 b42)
  have b64 : ¬ v 64 := u9x0 (d11964 v h) b35 b71 b48 b33 b6 (neg2 b49) (neg2 b42) b36
  have b47 : ¬ v 47 := u5x0 (d11967 v h) b6 (neg2 b34) (neg2 b42) b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b62 : v 62 := u8x0 (d11969 v h) b47 b64 b35 b48 b33 b6 b36
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b82 : ¬ v 82 := u5x3 h.g41.c7503 (neg2 b68) b33 (neg2 b75) b47
  have b90 : ¬ v 90 := u4x0 h.g8.c1051 b6 (neg2 b50) b70
  have b76 : ¬ v 76 := u5x2 h.g43.c7687 (neg2 b50) b6 b82 b89
  exact u4x4 h.g29.c4903 (neg2 b62) b36 b76 b90

theorem d11971 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 5 ∨ v 7 ∨ v 48 ∨ v 33 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b91 : ¬ v 91 := u5x4 h.g47.c8183 (neg2 b50) b7 b35 b82
  have b89 : v 89 := u5x4 h.g47.c8182 (neg2 b50) b7 b35 b82
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b63 : v 63 := u5x3 h.g8.c1020 (neg2 b89) b5 (neg2 b50) b7
  have b77 : ¬ v 77 := u4x0 h.g6.c705 b7 b5 b61
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  exact u5x5 h.g26.c4459 (neg2 b83) b48 b47 (neg2 b63) b69

theorem d11972 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 48 ∨ ¬ v 62 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b40 : v 40 := u4x1 h.g40.c7353 (neg2 b62) b33 b47
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b50 : ¬ v 50 := u8x0 (d11971 v h) b5 b7 b48 b33 b47 b35 b36
  have b64 : v 64 := u4x3 h.g19.c3523 b36 b50 (neg2 b62)
  have b69 : ¬ v 69 := u4x3 h.g19.c3524 b36 b50 (neg2 b62)
  have b84 : v 84 := u5x3 h.g40.c7401 (neg2 b64) b5 b33 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b85 : v 85 := u4x3 h.g46.c8077 b7 b35 (neg2 b84)
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  exact u4x4 (d11553 v h) (neg2 b64) b63 b5 (neg2 b85)

theorem d11973 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 64 ∨ v 48 ∨ ¬ v 40 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b61 : ¬ v 61 := u4x0 h.g40.c7320 b33 b83 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b7 : v 7 := u4x1 h.g5.c687 (neg2 b77) b54 b61
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b26 : ¬ v 26 := u4x0 h.g3.c356 (neg2 b40) (neg2 b28) (neg2 b42)
  have b80 : v 80 := u4x2 h.g39.c7158 b19 b33 b47
  have b81 : v 81 := u4x2 h.g39.c7185 b26 b33 b47
  have b24 : v 24 := u5x1 h.g13.c2734 (neg2 b80) b26 b27 b69
  have b17 : v 17 := u5x1 h.g11.c2086 (neg2 b80) b19 b20 b69
  have b25 : v 25 := u5x1 h.g14.c2761 (neg2 b81) b26 b27 b69
  have b18 : v 18 := u5x1 h.g11.c2113 (neg2 b81) b19 b20 b69
  exact u4x4 h.g2.c243 (neg2 b17) (neg2 b24) (neg2 b18) (neg2 b25)

theorem d11974 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 48 ∨ ¬ v 62 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : ¬ v 41 := u9x0 (d11972 v h) b48 (neg2 b62) b33 b47 b35 (neg2 b6) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b40 : v 40 := u4x1 h.g40.c7353 (neg2 b62) b33 b47
  have b69 : v 69 := u10x0 (d11973 v h) (neg2 b64) b48 (neg2 b40) b33 b47 b35 (neg2 b6) (neg2 b42) b36
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b56 : v 56 := u4x2 h.g22.c3959 (neg2 b90) b41 (neg2 b69)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b61 : ¬ v 61 := u5x3 h.g17.c3326 (neg2 b84) b35 b33 (neg2 b68)
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b5 : v 5 := u5x1 h.g5.c641 (neg2 b75) (neg2 b50) b61 (neg2 b64)
  exact u4x4 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b7) (neg2 b42)

theorem d11975 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 7 ∨ ¬ v 43 ∨ v 64 ∨ ¬ v 40 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b19 : ¬ v 19 := u4x0 h.g2.c293 (neg2 b40) (neg2 b21) (neg2 b42)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  exact u4x4 h.g10.c1762 b15 b19 b20 b64

theorem d11976 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 57 ∨ ¬ v 29 ∨ ¬ v 89 ∨ v 70 ∨ v 64 ∨ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b22 : ¬ v 22 := u6x2 (d9635 v h) (neg2 b89) b26 b33 (neg2 b29) b70
  exact u4x4 h.g12.c2404 b22 b26 b57 b64

theorem d11977 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 62 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b40 : v 40 := u4x1 h.g40.c7353 (neg2 b62) b33 b47
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b64 : ¬ v 64 := u9x0 (d11974 v h) b48 (neg2 b62) b33 b47 b35 (neg2 b6) (neg2 b42) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3532 b36 (neg2 b62) b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b41 : ¬ v 41 := u9x0 (d11972 v h) b48 (neg2 b62) b33 b47 b35 (neg2 b6) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b56 : v 56 := u4x2 h.g22.c3959 (neg2 b90) b41 (neg2 b69)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b82 : ¬ v 82 := u5x3 h.g41.c7503 (neg2 b68) b33 (neg2 b75) b47
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b61 : ¬ v 61 := u5x3 h.g17.c3326 (neg2 b84) b35 b33 (neg2 b68)
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b21 : ¬ v 21 := u8x0 (d11975 v h) (neg2 b7) (neg2 b43) b64 (neg2 b40) (neg2 b6) (neg2 b49) (neg2 b42)
  have b19 : v 19 := u4x1 h.g11.c1947 (neg2 b75) b61 b21
  have b54 : v 54 := u4x2 h.g11.c1983 (neg2 b77) b21 b61
  have b91 : ¬ v 91 := u4x3 h.g46.c8132 b21 b35 (neg2 b84)
  have b20 : v 20 := u4x3 h.g11.c2178 (neg2 b84) b21 b55
  have b89 : v 89 := u4x3 h.g47.c8290 (neg2 b54) b35 b82
  have b29 : v 29 := u5x2 h.g31.c5107 (neg2 b69) b36 (neg2 b78) b91
  have b57 : ¬ v 57 := u5x3 h.g8.c1021 (neg2 b89) b5 (neg2 b50) b70
  have b26 : v 26 := u7x0 (d11976 v h) b57 (neg2 b29) (neg2 b89) b70 b64 b33
  have b28 : ¬ v 28 := u4x2 h.g3.c356 (neg2 b26) (neg2 b40) (neg2 b42)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20)
  exact u4x4 h.g14.c2826 (neg2 b84) b28 b55 b27

theorem d11978 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b40 : v 40 := u4x1 h.g40.c7353 (neg2 b62) b33 b47
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b64 : ¬ v 64 := u9x0 (d11974 v h) b48 (neg2 b62) b33 b47 b35 (neg2 b6) (neg2 b42) b36
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b69 : ¬ v 69 := u8x0 (d11977 v h) (neg2 b62) b33 b47 b35 (neg2 b34) (neg2 b42) b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : ¬ v 89 := u4x0 h.g18.c3459 b33 b63 b35
  have b7 : v 7 := u5x1 h.g47.c8182 (neg2 b50) b35 b82 b89
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b21 : ¬ v 21 := u8x0 (d11975 v h) (neg2 b7) (neg2 b43) b64 (neg2 b40) (neg2 b6) (neg2 b49) (neg2 b42)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b87 : v 87 := u4x3 h.g46.c8131 b21 b35 (neg2 b84)
  have b31 : v 31 := u5x1 h.g18.c3405 (neg2 b87) b33 b63 b35
  have b3 : v 3 := u5x1 h.g7.c964 (neg2 b87) (neg2 b50) b63 b70
  exact u4x4 h.g0.c77 (neg2 b3) (neg2 b31) (neg2 b6) (neg2 b34)

theorem d11979 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 63 ∨ v 64 ∨ v 62 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b40 : v 40 := u4x3 h.g40.c7380 (neg2 b63) b47 b33
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b21 : ¬ v 21 := u8x0 (d11975 v h) (neg2 b7) (neg2 b43) b64 (neg2 b40) (neg2 b6) (neg2 b49) (neg2 b42)
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b20 : v 20 := u5x1 h.g11.c2145 (neg2 b83) b55 b62 b21
  have b15 : v 15 := u5x1 h.g11.c2010 (neg2 b78) b55 b62 b21
  have b29 : v 29 := u5x1 h.g16.c3162 (neg2 b78) b33 b62 b35
  exact u4x4 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b20) (neg2 b34)

theorem d11980 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 64 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : ¬ v 62 := u7x0 (d11978 v h) b33 b47 b35 (neg2 b34) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b7 : ¬ v 7 := u11x0 (d11979 v h) (neg2 b63) b64 b62 b33 b47 b35 (neg2 b6) (neg2 b49) (neg2 b34) (neg2 b42)
  have b78 : ¬ v 78 := u4x2 (d11586 v h) (neg2 b50) b62 b7
  exact u4x4 h.g46.c8074 b7 b35 b78 b85

theorem d11981 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : ¬ v 62 := u7x0 (d11978 v h) b33 b47 b35 (neg2 b34) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b50 : ¬ v 50 := u8x0 (d11980 v h) b64 b33 b47 b35 (neg2 b34) (neg2 b42) b36
  have b41 : v 41 := u4x2 h.g19.c3526 b36 b50 b64
  have b57 : v 57 := u4x2 h.g19.c3520 b36 b50 b64
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b85 : ¬ v 85 := u4x2 (d11636 v h) b76 (neg2 b57) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  have b5 : v 5 := u4x2 (d11652 v h) (neg2 b57) (neg2 b78) b7
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u4x4 h.g39.c7164 b19 b33 b40 b47

theorem d11982 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 5 ∨ v 75 ∨ v 48 ∨ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u4x1 h.g44.c7821 (neg2 b55) b75 b48
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b83 : v 83 := u9x4 (d11961 v h) b47 (neg2 b55) (neg2 b5) b35 b48 b33 (neg2 b42) b36
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b69 : v 69 := u5x4 h.g26.c4459 (neg2 b83) b48 b47 (neg2 b63)
  exact u4x4 h.g41.c7542 (neg2 b69) b40 b33 b47

theorem d11983 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 5 ∨ v 56 ∨ v 70 ∨ v 33 ∨ v 47 ∨ ¬ v 6 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u5x3 h.g21.c3823 (neg2 b85) b36 b56 b70
  have b40 : v 40 := u6x0 (d9910 v h) (neg2 b85) b33 b36 b47 b70
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d11984 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b62 : ¬ v 62 := u7x0 (d11978 v h) b33 b47 b35 (neg2 b34) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b64 : v 64 := u7x0 (d11981 v h) b33 b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : v 5 := u5x1 h.g40.c7401 (neg2 b64) b33 b84 b47
  have b55 : ¬ v 55 := u10x0 (d11982 v h) (neg2 b5) b75 b48 b33 b47 b35 (neg2 b6) (neg2 b42) b36
  have b78 : ¬ v 78 := u4x2 (d11569 v h) (neg2 b64) b62 b55
  have b85 : ¬ v 85 := u8x0 (d11983 v h) (neg2 b5) b56 b70 b33 b47 (neg2 b6) b36
  have b7 : v 7 := u4x0 h.g46.c8074 b35 b78 b85
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b63 : ¬ v 63 := u4x0 h.g40.c7380 b47 b33 b40
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b91 : ¬ v 91 := u4x0 h.g19.c3513 b35 b33 b63
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  exact u4x4 h.g13.c2637 (neg2 b77) b28 b54 b27

theorem d11985 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 41 ∨ v 48 ∨ ¬ v 64 ∨ v 5 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b61 : v 61 := u4x3 (d11734 v h) (neg2 b71) (neg2 b64) b5
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  exact u4x4 h.g19.c3498 (neg2 b91) b35 b56 (neg2 b61)

theorem d11986 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 57 ∨ ¬ v 62 ∨ v 41 ∨ v 48 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b29 : v 29 := u4x2 h.g30.c4921 (neg2 b62) b36 b90
  have b27 : v 27 := u4x0 h.g43.c7668 (neg2 b76) b41 b48
  have b28 : ¬ v 28 := u4x3 h.g0.c63 (neg2 b6) (neg2 b27) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c334 (neg2 b33) (neg2 b27) (neg2 b34)
  exact u4x4 h.g12.c2406 b22 b26 b57 b28

theorem d11987 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 90 ∨ v 85 ∨ ¬ v 78 ∨ v 41 ∨ v 48 ∨ ¬ v 7 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u4x3 h.g22.c3959 (neg2 b90) b41 b56
  have b70 : v 70 := u4x3 h.g22.c3958 (neg2 b90) b41 b56
  have b43 : v 43 := u5x1 h.g25.c4327 (neg2 b78) b47 b48 b69
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u7x0 (d11492 v h) b4 b39 (neg2 b46) (neg2 b45) b36 (neg2 b43)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d11988 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 64 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u8x0 (d11985 v h) b41 b48 (neg2 b64) b5 b47 b35 b36
  have b62 : v 62 := u4x1 (d11737 v h) (neg2 b64) b5 (neg2 b78)
  have b57 : ¬ v 57 := u4x1 (d11740 v h) (neg2 b64) (neg2 b78) b5
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b90 : v 90 := u10x0 (d11986 v h) b57 (neg2 b62) b41 b48 (neg2 b7) (neg2 b33) (neg2 b6) (neg2 b34) b36
  have b56 : v 56 := u11x0 (d11987 v h) (neg2 b90) b85 (neg2 b78) b41 b48 (neg2 b7) b47 (neg2 b49) (neg2 b42) b36
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b84 : v 84 := u5x3 h.g40.c7392 (neg2 b64) b5 (neg2 b75) b47
  have b61 : v 61 := u4x2 h.g5.c650 (neg2 b75) b5 (neg2 b64)
  have b55 : ¬ v 55 := u4x2 h.g22.c3967 (neg2 b90) b41 b70
  exact u5x5 h.g17.c3308 (neg2 b84) b35 b55 (neg2 b61) (neg2 b68)

theorem d11989 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ ¬ v 61 ∨ v 48 ∨ v 41 ∨ ¬ v 62 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b69 : ¬ v 69 := u4x0 h.g45.c8019 b41 (neg2 b76) b48
  exact u4x4 h.g26.c4462 (neg2 b83) b48 b47 b69

theorem d11990 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 41 ∨ ¬ v 62 ∨ v 7 ∨ ¬ v 64 ∨ v 5 ∨ v 47 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b75 : ¬ v 75 := u5x2 h.g40.c7392 (neg2 b64) b5 b84 b47
  have b77 : v 77 := u5x2 h.g40.c7383 (neg2 b64) b5 b84 b47
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b61 : v 61 := u5x3 h.g6.c704 (neg2 b77) b7 b5 (neg2 b64)
  have b91 : ¬ v 91 := u4x0 h.g19.c3498 b35 b56 (neg2 b61)
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b90 : v 90 := u8x0 (d11989 v h) (neg2 b61) b48 b41 (neg2 b62) b47 b35 b36
  have b70 : v 70 := u4x3 h.g22.c3958 (neg2 b90) b41 b56
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b44 : v 44 := u4x0 h.g23.c4058 b47 b48 (neg2 b70)
  have b39 : ¬ v 39 := u4x0 h.g4.c438 (neg2 b46) (neg2 b42) (neg2 b49)
  have b37 : ¬ v 37 := u4x0 h.g4.c431 (neg2 b44) (neg2 b42) (neg2 b49)
  have b4 : v 4 := u4x0 h.g34.c6442 b71 b39 b85
  have b2 : v 2 := u4x0 h.g31.c5146 b71 b37 b85
  exact u4x4 h.g1.c113 (neg2 b2) (neg2 b44) (neg2 b4) (neg2 b46)

theorem d11991 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 78 ∨ ¬ v 64 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b7 : ¬ v 7 := u7x0 (d11988 v h) (neg2 b64) b47 b35 (neg2 b34) (neg2 b42) b36
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b57 : ¬ v 57 := u4x0 (d11652 v h) (neg2 b78) b5 b7
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b48 : v 48 := u11x0 (d11990 v h) b41 (neg2 b62) b7 (neg2 b64) b5 b47 b35 (neg2 b49) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u3x1 (d11441 v h) (neg2 b34) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b43 : v 43 := u4x0 h.g23.c4025 b47 b57 (neg2 b70)
  have b77 : v 77 := u5x2 h.g40.c7389 (neg2 b64) b5 b40 b47
  have b85 : v 85 := u10x5 (d11370 v h) (neg2 b43) (neg2 b49) b41 (neg2 b77) b75 b7 b35 (neg2 b34) (neg2 b48)
  exact u8x8 (d11376 v h) (neg2 b43) b41 b47 (neg2 b85) b7 b35 (neg2 b34) (neg2 b48)

theorem d11992 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 64 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u7x0 (d11988 v h) (neg2 b64) b47 b35 (neg2 b34) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b41 : v 41 := u8x0 (d11991 v h) (neg2 b78) (neg2 b64) b47 b35 (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b61 : v 61 := u4x1 (d11614 v h) (neg2 b71) b5 b7
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  exact u4x4 h.g48.c8480 (neg2 b61) b35 b83 (neg2 b91)

theorem d11993 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b7 : ¬ v 7 := u7x0 (d11988 v h) (neg2 b64) b47 b35 (neg2 b34) (neg2 b42) b36
  have b78 : ¬ v 78 := u7x0 (d11992 v h) (neg2 b64) b47 b35 (neg2 b34) (neg2 b42) b36
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  exact u3x3 (d11692 v h) (neg2 b71) (neg2 b85) b36

theorem d11994 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 7 ∨ v 5 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : v 71 := u4x1 h.g38.c7086 b5 b78 b47
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  exact u3x3 (d11692 v h) (neg2 b71) (neg2 b85) b36

theorem d11995 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 63 ∨ ¬ v 90 ∨ v 41 ∨ v 48 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : ¬ v 75 := u4x2 h.g40.c7365 (neg2 b63) b47 b83
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  exact u4x4 h.g22.c3958 (neg2 b90) b41 b56 b70

theorem d11996 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 41 ∨ v 48 ∨ ¬ v 50 ∨ ¬ v 62 ∨ v 7 ∨ v 5 ∨ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b63 : v 63 := u5x3 h.g8.c1020 (neg2 b89) b5 (neg2 b50) b7
  have b83 : v 83 := u6x0 (d11995 v h) (neg2 b63) (neg2 b90) b41 b48 b47
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b76 : ¬ v 76 := u5x2 h.g45.c8016 (neg2 b69) b41 (neg2 b83) b48
  have b77 : v 77 := u5x2 h.g45.c8007 (neg2 b69) b41 (neg2 b83) b48
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b82 : ¬ v 82 := u5x3 h.g40.c7358 (neg2 b63) b47 b76 (neg2 b89)
  exact u5x5 h.g47.c8174 (neg2 b50) b7 (neg2 b77) b82 (neg2 b91)

theorem d11997 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 63 ∨ v 91 ∨ v 82 ∨ v 84 ∨ v 41 ∨ v 48 ∨ ¬ v 43 ∨ ¬ v 62 ∨ v 57 ∨ v 7 ∨ ¬ v 33 ∨ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b29 : v 29 := u8x2 (d10037 v h) (neg2 b69) b41 b48 b82 b57 b7 b36
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b56 : v 56 := u4x2 h.g22.c3959 (neg2 b90) b41 (neg2 b69)
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b32 : v 32 := u4x1 h.g37.c7021 (neg2 b68) b84 b91
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b39 : ¬ v 39 := u7x2 (d9490 v h) (neg2 b33) (neg2 b62) (neg2 b75) (neg2 b29) (neg2 b43) (neg2 b32)
  exact u4x4 h.g37.c6876 (neg2 b63) b46 b76 b39

theorem d11998 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 64 ∨ v 5 ∨ ¬ v 33 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : v 78 := u6x0 (d11994 v h) b7 b5 b47 b35 b36
  have b57 : ¬ v 57 := u4x0 (d11652 v h) (neg2 b78) b5 b7
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b43 : v 43 := u4x0 h.g23.c4024 b47 b57 b64
  have b48 : ¬ v 48 := u3x2 (d11441 v h) (neg2 b34) (neg2 b40)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b71 : ¬ v 71 := u9x0 (d11996 v h) b41 b48 (neg2 b50) (neg2 b62) b7 b5 b47 b36
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b91 : ¬ v 91 := u5x4 h.g47.c8183 (neg2 b50) b7 b35 b82
  have b89 : v 89 := u5x4 h.g47.c8182 (neg2 b50) b7 b35 b82
  have b63 : v 63 := u5x3 h.g8.c1020 (neg2 b89) b5 (neg2 b50) b7
  have b69 : ¬ v 69 := u14x0 (d11997 v h) (neg2 b63) b91 b82 b84 b41 b48 (neg2 b43) (neg2 b62) b57 b7 (neg2 b33) b47 b36
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b90 : ¬ v 90 := u6x2 (d11995 v h) b83 (neg2 b63) b41 b48 b47
  have b27 : v 27 := u4x0 h.g43.c7668 (neg2 b76) b41 b48
  have b29 : v 29 := u4x2 h.g30.c4921 (neg2 b62) b36 b90
  have b22 : ¬ v 22 := u4x0 h.g2.c320 (neg2 b29) (neg2 b27) (neg2 b34)
  have b26 : ¬ v 26 := u4x0 h.g3.c334 (neg2 b33) (neg2 b27) (neg2 b34)
  exact u4x4 h.g12.c2404 b22 b26 b57 b64

theorem d11999 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 29 ∨ ¬ v 75 ∨ v 76 ∨ v 83 ∨ ¬ v 62 ∨ ¬ v 43 ∨ ¬ v 33 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b39 : ¬ v 39 := u7x2 (d9490 v h) (neg2 b33) (neg2 b62) (neg2 b75) (neg2 b29) (neg2 b43) (neg2 b32)
  exact u5x5 h.g37.c6843 (neg2 b62) b39 b76 b83 b46

theorem d12000 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 62 ∨ v 71 ∨ ¬ v 50 ∨ v 55 ∨ ¬ v 43 ∨ ¬ v 7 ∨ ¬ v 33 ∨ v 47 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b57 : ¬ v 57 := u4x0 (d11572 v h) b69 (neg2 b78) b55
  have b90 : v 90 := u10x0 (d11986 v h) b57 (neg2 b62) b41 b48 (neg2 b7) (neg2 b33) (neg2 b6) (neg2 b34) b36
  have b56 : v 56 := u11x0 (d11987 v h) (neg2 b90) b85 (neg2 b78) b41 b48 (neg2 b7) b47 (neg2 b49) (neg2 b42) b36
  have b63 : ¬ v 63 := u6x1 (d11995 v h) b83 (neg2 b90) b41 b48 b47
  have b76 : ¬ v 76 := u4x2 h.g44.c7851 (neg2 b56) b48 b82
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b89 : ¬ v 89 := u5x0 h.g8.c1018 b5 (neg2 b50) b63 b70
  have b29 : v 29 := u4x2 (d11715 v h) b89 (neg2 b50) b36
  have b32 : ¬ v 32 := u8x0 (d11999 v h) (neg2 b29) (neg2 b75) b76 b83 (neg2 b62) (neg2 b43) (neg2 b33)
  have b46 : v 46 := u4x1 h.g36.c6699 (neg2 b56) b32 b82
  have b4 : v 4 := u5x1 h.g35.c6535 (neg2 b50) b32 b82 b89
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d12001 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 77 ∨ ¬ v 69 ∨ v 82 ∨ v 21 ∨ ¬ v 40 ∨ v 41 ∨ ¬ v 33 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b52 : ¬ v 52 := u5x0 h.g47.c8236 b21 b35 b82 b89
  have b61 : v 61 := u4x3 h.g11.c1983 (neg2 b77) b21 b54
  have b38 : v 38 := u4x0 h.g19.c3581 b52 b41 (neg2 b69)
  have b31 : v 31 := u4x0 h.g15.c3093 b52 (neg2 b61) b35
  exact u4x4 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33) (neg2 b40)

theorem d12002 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 71 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b64 : ¬ v 64 := u6x0 (d11993 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u8x0 (d11998 v h) b64 b5 (neg2 b33) b47 b35 (neg2 b34) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b21 : ¬ v 21 := u8x0 (d11975 v h) (neg2 b7) (neg2 b43) b64 (neg2 b40) (neg2 b6) (neg2 b49) (neg2 b42)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b69 : v 69 := u12x0 (d12000 v h) (neg2 b62) b71 (neg2 b50) b55 (neg2 b43) (neg2 b7) (neg2 b33) b47 (neg2 b34) (neg2 b42) b36
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b56 : v 56 := u11x0 (d11987 v h) (neg2 b90) b85 (neg2 b78) b41 b48 (neg2 b7) b47 (neg2 b49) (neg2 b42) b36
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b89 : v 89 := u9x0 (d12001 v h) (neg2 b77) (neg2 b69) b82 b21 (neg2 b40) b41 (neg2 b33) b35
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b63 : v 63 := u5x3 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b70
  have b83 : v 83 := u4x3 h.g40.c7365 (neg2 b63) b47 (neg2 b75)
  have b20 : v 20 := u4x1 h.g11.c2151 (neg2 b83) b55 b21
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  have b61 : v 61 := u4x3 h.g11.c2001 (neg2 b77) b21 b19
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  have b29 : v 29 := u5x1 h.g16.c3147 (neg2 b78) b55 (neg2 b61) b35
  exact u4x4 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b20) (neg2 b34)

theorem d12003 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b64 : ¬ v 64 := u6x0 (d11993 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b7 : v 7 := u8x0 (d11998 v h) b64 b5 (neg2 b33) b47 b35 (neg2 b34) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b21 : ¬ v 21 := u8x0 (d11975 v h) (neg2 b7) (neg2 b43) b64 (neg2 b40) (neg2 b6) (neg2 b49) (neg2 b42)
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b62 : ¬ v 62 := u7x0 (d12002 v h) b71 b47 b35 (neg2 b34) (neg2 b42) b36
  have b69 : v 69 := u4x2 (d11576 v h) b62 (neg2 b78) b5
  have b29 : v 29 := u5x1 h.g16.c3144 (neg2 b78) b55 b62 b35
  have b15 : v 15 := u5x1 h.g11.c2010 (neg2 b78) b55 b62 b21
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  have b89 : v 89 := u9x0 (d12001 v h) (neg2 b77) (neg2 b69) b82 b21 (neg2 b40) b41 (neg2 b33) b35
  exact u4x4 h.g12.c2331 (neg2 b89) b19 b20 b21

theorem d12004 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 71 ∨ v 41 ∨ v 48 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b91 : v 91 := u4x3 h.g31.c5101 (neg2 b69) b36 (neg2 b71)
  have b54 : v 54 := u5x2 h.g20.c3635 (neg2 b71) b36 b41 (neg2 b69)
  have b82 : v 82 := u4x2 h.g47.c8291 (neg2 b54) b35 (neg2 b91)
  have b63 : v 63 := u4x3 h.g19.c3504 (neg2 b91) b35 (neg2 b54)
  exact u4x4 h.g40.c7359 (neg2 b63) b47 b76 (neg2 b82)

theorem d12005 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 39 ∨ v 85 ∨ ¬ v 43 ∨ v 48 ∨ ¬ v 7 ∨ v 47 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : ¬ v 39 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4085 b47 b48 (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u7x0 (d11492 v h) b4 b39 (neg2 b46) (neg2 b45) b36 (neg2 b43)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d12006 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 83 ∨ ¬ v 71 ∨ ¬ v 7 ∨ v 64 ∨ ¬ v 33 ∨ v 47 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b40 : v 40 := u4x1 h.g19.c3544 b36 b41 b64
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b75 : ¬ v 75 := u4x1 h.g38.c7095 b5 b78 b47
  have b39 : ¬ v 39 := u7x0 (d11462 v h) b85 b78 (neg2 b33) (neg2 b42) (neg2 b7) (neg2 b40)
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b70 : ¬ v 70 := u10x0 (d12005 v h) b39 b85 (neg2 b43) b48 (neg2 b7) b47 (neg2 b49) (neg2 b42) b36
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b63 : v 63 := u5x3 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b70
  have b88 : ¬ v 88 := u5x0 h.g22.c3904 b39 b56 b41 b70
  have b76 : v 76 := u5x2 h.g40.c7354 (neg2 b63) b47 b83 b90
  have b27 : v 27 := u4x0 h.g43.c7666 (neg2 b76) b41 b88
  have b22 : v 22 := u4x0 h.g27.c4561 (neg2 b71) b36 b88
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b15 : ¬ v 15 := u4x0 h.g2.c236 (neg2 b22) (neg2 b20) (neg2 b27)
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  exact u4x4 h.g10.c1756 b15 b19 b57 b64

theorem d12007 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b33 : v 33 := u6x0 (d11984 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b64 : ¬ v 64 := u6x0 (d11993 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u8x0 (d11998 v h) b64 b5 (neg2 b33) b47 b35 (neg2 b34) b36
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b55 : ¬ v 55 := u4x1 h.g19.c3535 b36 b41 b64
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b71 : v 71 := u6x0 (d12003 v h) b47 b35 (neg2 b34) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b89 : v 89 := u4x2 (d11732 v h) (neg2 b71) (neg2 b50) b36
  have b69 : ¬ v 69 := u7x0 (d12004 v h) (neg2 b71) b41 b48 b47 b35 b36
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b78 : v 78 := u10x0 (d12006 v h) b83 (neg2 b71) (neg2 b7) b64 (neg2 b33) b47 (neg2 b34) (neg2 b42) b36
  have b57 : ¬ v 57 := u4x0 (d11572 v h) b69 (neg2 b78) b55
  have b62 : v 62 := u4x0 (d11576 v h) (neg2 b78) b69 b5
  have b90 : v 90 := u10x0 (d11986 v h) b57 (neg2 b62) b41 b48 (neg2 b7) (neg2 b33) (neg2 b6) (neg2 b34) b36
  have b56 : v 56 := u11x0 (d11987 v h) (neg2 b90) b85 (neg2 b78) b41 b48 (neg2 b7) b47 (neg2 b49) (neg2 b42) b36
  have b63 : ¬ v 63 := u6x1 (d11995 v h) b83 (neg2 b90) b41 b48 b47
  have b75 : v 75 := u5x2 h.g44.c7847 (neg2 b56) b48 b41 (neg2 b90)
  have b70 : v 70 := u5x4 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b63
  exact u4x4 h.g24.c4247 (neg2 b75) b47 b48 (neg2 b70)

theorem d12008 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 71 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b75 : ¬ v 75 := u4x1 h.g38.c7099 b5 b40 b85
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b61 : v 61 := u4x3 (d11734 v h) (neg2 b71) (neg2 b64) b5
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  exact u4x4 h.g19.c3498 (neg2 b91) b35 b56 (neg2 b61)

theorem d12009 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 7 ∨ ¬ v 71 ∨ v 48 ∨ v 40 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b43 : v 43 := u3x2 (d10871 v h) (neg2 b71) (neg2 b78)
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b61 : v 61 := u4x1 (d11614 v h) (neg2 b71) b5 b7
  have b57 : ¬ v 57 := u4x0 (d11646 v h) (neg2 b71) b5 b7
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u4x1 h.g15.c3045 b29 b57 b35
  have b50 : v 50 := u4x1 h.g15.c3036 b29 b57 b35
  have b89 : v 89 := u4x0 (d11715 v h) (neg2 b50) b29 b36
  have b41 : v 41 := u9x8 (d10228 v h) b40 (neg2 b62) (neg2 b78) (neg2 b61) b5 b36 b29 b48
  have b70 : v 70 := u9x8 (d10481 v h) b7 (neg2 b34) (neg2 b78) (neg2 b41) b35 b36 b29 b5
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  exact u4x4 h.g40.c7334 (neg2 b62) b40 b76 (neg2 b89)

theorem d12010 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 33 ∨ v 7 ∨ ¬ v 71 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b89 : ¬ v 89 := u4x0 h.g18.c3462 b33 (neg2 b61) b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3516 b35 b33 (neg2 b61)
  have b50 : ¬ v 50 := u4x1 (d11732 v h) (neg2 b71) b89 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b64 : ¬ v 64 := u4x0 (d11700 v h) (neg2 b71) b36 b91
  have b62 : ¬ v 62 := u4x2 h.g19.c3523 b36 b50 b64
  exact u4x4 (d11571 v h) b62 (neg2 b78) b7 b55

theorem d12011 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : ¬ v 7 := u7x0 (d12008 v h) (neg2 b71) b48 b35 (neg2 b34) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b43 : v 43 := u3x2 (d10871 v h) (neg2 b71) (neg2 b78)
  have b5 : v 5 := u9x0 (d12009 v h) b7 (neg2 b71) b48 b40 (neg2 b47) b35 (neg2 b34) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b61 : ¬ v 61 := u6x0 (d12010 v h) b33 b7 (neg2 b71) b35 b36
  have b69 : ¬ v 69 := u5x4 h.g20.c3647 (neg2 b71) b36 b40 b61
  have b68 : v 68 := u5x4 h.g20.c3646 (neg2 b71) b36 b40 b61
  have b54 : v 54 := u4x3 (d11613 v h) b61 (neg2 b71) b7
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  have b91 : v 91 := u4x3 h.g41.c7513 (neg2 b68) b33 b40
  have b29 : v 29 := u4x1 h.g28.c4705 (neg2 b54) b36 b89
  have b63 : v 63 := u5x3 h.g19.c3503 (neg2 b91) b35 (neg2 b54) (neg2 b68)
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b20 : v 20 := u7x0 (d11767 v h) (neg2 b82) b55 b69 (neg2 b47) (neg2 b43) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b66 : ¬ v 66 := u5x4 h.g10.c1838 (neg2 b71) b15 b19 b61
  have b52 : ¬ v 52 := u5x0 h.g28.c4642 b15 (neg2 b71) b36 b89
  have b31 : v 31 := u4x1 h.g34.c6374 (neg2 b68) b84 (neg2 b87)
  have b45 : v 45 := u4x0 h.g23.c4063 b52 (neg2 b63) b66
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d12012 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 90 ∨ v 69 ∨ v 57 ∨ v 55 ∨ ¬ v 63 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 48 ∨ v 40 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b83 : ¬ v 83 := u5x0 h.g26.c4441 b48 b55 (neg2 b63) b69
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b20 : v 20 := u7x0 (d11767 v h) (neg2 b82) b55 b69 (neg2 b47) (neg2 b43) (neg2 b78)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b59 : ¬ v 59 := u4x2 h.g11.c2137 (neg2 b82) b19 b69
  have b21 : v 21 := u4x3 h.g10.c1758 b15 b19 b57
  have b31 : v 31 := u4x0 h.g15.c3108 b33 b59 b35
  have b41 : ¬ v 41 := u4x1 h.g2.c294 (neg2 b20) (neg2 b21) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  have b76 : v 76 := u5x2 h.g34.c6221 (neg2 b63) b45 b83 (neg2 b87)
  exact u4x4 h.g45.c8046 (neg2 b70) b48 (neg2 b76) b41

theorem d12013 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 29 ∨ v 57 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d12014 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 91 ∨ ¬ v 78 ∨ v 61 ∨ ¬ v 5 ∨ v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u6x0 (d12011 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8060 b7 b71 (neg2 b91)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b57 : ¬ v 57 := u4x1 (d11581 v h) (neg2 b78) b55 b7
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b82 : ¬ v 82 := u15x0 (d12012 v h) (neg2 b90) b69 b57 b55 (neg2 b63) (neg2 b78) (neg2 b5) b48 b40 (neg2 b47) b35 (neg2 b6) (neg2 b34) (neg2 b42)
  have b54 : ¬ v 54 := u4x0 h.g47.c8291 b35 b82 (neg2 b91)
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  have b70 : ¬ v 70 := u5x0 h.g45.c8030 b48 b77 b84 (neg2 b90)
  have b41 : v 41 := u4x1 h.g22.c3976 (neg2 b90) b40 b70
  have b20 : ¬ v 20 := u8x0 (d12013 v h) (neg2 b41) (neg2 b29) b57 (neg2 b5) (neg2 b6) (neg2 b34) (neg2 b42)
  have b15 : v 15 := u5x1 h.g11.c2014 (neg2 b78) b55 b20 b69
  have b19 : v 19 := u4x2 h.g12.c2356 (neg2 b90) b20 b70
  exact u4x4 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b19) (neg2 b47)

theorem d12015 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 69 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 91 ∨ ¬ v 78 ∨ v 89 ∨ v 48 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b80 : v 80 := u4x2 h.g46.c8129 b21 b35 (neg2 b91)
  have b56 : v 56 := u4x2 h.g12.c2367 (neg2 b91) b21 b20
  have b45 : v 45 := u5x1 h.g25.c4372 (neg2 b80) (neg2 b56) b48 b69
  have b43 : v 43 := u5x1 h.g25.c4315 (neg2 b78) (neg2 b56) (neg2 b63) b69
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  exact u4x4 h.g33.c6028 (neg2 b55) b38 b31 b89

theorem d12016 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 55 ∨ v 84 ∨ ¬ v 63 ∨ ¬ v 91 ∨ ¬ v 78 ∨ v 89 ∨ v 61 ∨ v 7 ∨ v 48 ∨ ¬ v 47 ∨ v 35 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b69 : ¬ v 69 := u5x4 h.g21.c3746 (neg2 b75) b40 (neg2 b55) b61
  have b29 : v 29 := u4x2 h.g28.c4732 (neg2 b55) b36 b89
  have b21 : v 21 := u13x0 (d12015 v h) b20 b69 (neg2 b29) (neg2 b55) (neg2 b63) (neg2 b91) (neg2 b78) b89 b48 b35 (neg2 b49) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b83 : ¬ v 83 := u4x0 h.g11.c2167 b20 b19 b69
  have b82 : ¬ v 82 := u4x0 h.g11.c2140 b19 b20 b69
  have b15 : v 15 := u5x1 h.g11.c2032 (neg2 b78) b19 b20 b69
  have b57 : ¬ v 57 := u5x0 h.g48.c8372 b7 b35 b83 (neg2 b91)
  have b54 : ¬ v 54 := u4x0 h.g47.c8291 b35 b82 (neg2 b91)
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b77 : ¬ v 77 := u4x0 h.g5.c687 b7 b54 b61
  exact u4x4 (d11600 v h) b77 (neg2 b64) b84 b43

theorem d12017 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 78 ∨ v 89 ∨ v 61 ∨ ¬ v 5 ∨ v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b71 : ¬ v 71 := u6x0 (d12011 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b63 : v 63 := u4x3 h.g19.c3513 (neg2 b91) b35 b33
  have b84 : ¬ v 84 := u4x2 h.g45.c8060 b7 b71 (neg2 b91)
  have b55 : v 55 := u11x0 (d12014 v h) (neg2 b91) (neg2 b78) b61 (neg2 b5) b7 b48 b35 (neg2 b34) (neg2 b42) b36
  have b29 : v 29 := u4x2 h.g28.c4732 (neg2 b55) b36 b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b68 : v 68 := u4x3 h.g21.c3754 (neg2 b75) b40 b61
  have b69 : ¬ v 69 := u5x4 h.g21.c3746 (neg2 b75) b40 (neg2 b55) b61
  have b20 : v 20 := u15x0 (d12016 v h) (neg2 b55) b84 (neg2 b63) (neg2 b91) (neg2 b78) b89 b61 b7 b48 (neg2 b47) b35 (neg2 b49) (neg2 b42) b36
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b41 : ¬ v 41 := u7x5 (d11764 v h) (neg2 b20) (neg2 b6) (neg2 b5) b61 (neg2 b75) (neg2 b42)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b21 : v 21 := u4x3 h.g11.c1947 (neg2 b75) b19 b61
  have b66 : ¬ v 66 := u4x3 h.g10.c1946 (neg2 b75) b19 b61
  have b62 : v 62 := u5x3 h.g11.c2026 (neg2 b78) b15 b19 b69
  have b59 : ¬ v 59 := u5x3 h.g11.c2029 (neg2 b78) b15 b19 b69
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b38 : v 38 := u4x0 h.g20.c3598 b40 b41 b66
  have b31 : v 31 := u4x1 h.g34.c6374 (neg2 b68) b84 (neg2 b87)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b45 : ¬ v 45 := u4x1 h.g4.c435 (neg2 b38) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g0.c77 (neg2 b31) (neg2 b6) (neg2 b34)
  have b70 : v 70 := u5x4 h.g22.c3964 (neg2 b90) b41 (neg2 b55) (neg2 b62)
  have b77 : v 77 := u4x2 h.g34.c6411 (neg2 b70) b45 b84
  have b56 : ¬ v 56 := u4x1 h.g23.c4072 b45 (neg2 b63) b66
  have b50 : ¬ v 50 := u4x1 h.g4.c480 b3 b59 b7
  have b57 : ¬ v 57 := u5x3 h.g7.c959 (neg2 b87) b3 b56 (neg2 b64)
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b14 : v 14 := u7x0 (d11809 v h) (neg2 b90) (neg2 b29) b57 b56 b50 (neg2 b34)
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b12 : ¬ v 12 := u4x0 h.g2.c230 (neg2 b47) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x0 h.g1.c147 (neg2 b20) (neg2 b14) (neg2 b21)
  exact u4x4 h.g9.c1492 (neg2 b82) b12 b13 b69

theorem d12018 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 89 ∨ v 61 ∨ ¬ v 5 ∨ v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b91 : ¬ v 91 := u11x0 (d12017 v h) (neg2 b78) b89 b61 (neg2 b5) b7 b48 b35 (neg2 b34) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b57 : ¬ v 57 := u4x1 (d11581 v h) (neg2 b78) b55 b7
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b54 : v 54 := u5x2 h.g5.c685 (neg2 b77) b7 b61 b68
  have b82 : v 82 := u4x2 h.g47.c8290 (neg2 b54) b35 b89
  have b20 : v 20 := u7x0 (d11767 v h) (neg2 b82) b55 b69 (neg2 b47) (neg2 b43) (neg2 b78)
  have b63 : ¬ v 63 := u15x5 (d12012 v h) (neg2 b82) (neg2 b90) b69 b57 b55 (neg2 b78) (neg2 b5) b48 b40 (neg2 b47) b35 (neg2 b6) (neg2 b34) (neg2 b42)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b41 : ¬ v 41 := u8x1 (d12013 v h) (neg2 b20) (neg2 b29) b57 (neg2 b5) (neg2 b6) (neg2 b34) (neg2 b42)
  have b70 : v 70 := u5x4 h.g22.c3970 (neg2 b90) b41 b40 b63
  have b66 : ¬ v 66 := u5x0 h.g41.c7459 b19 b33 b40 b91
  have b59 : ¬ v 59 := u4x2 h.g11.c2137 (neg2 b82) b19 b69
  have b52 : ¬ v 52 := u5x0 h.g28.c4630 b15 b75 (neg2 b78) b89
  have b38 : v 38 := u4x0 h.g20.c3598 b40 b41 b66
  have b45 : v 45 := u4x0 h.g23.c4061 b52 b59 (neg2 b70)
  exact u4x4 h.g4.c435 (neg2 b38) (neg2 b45) (neg2 b42) (neg2 b49)

theorem d12019 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 75 ∨ ¬ v 29 ∨ v 91 ∨ v 78 ∨ v 89 ∨ ¬ v 5 ∨ v 71 ∨ v 48 ∨ v 40 ∨ ¬ v 47 ∨ ¬ v 6 ∨ ¬ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b66 : ¬ v 66 := u5x0 h.g41.c7459 b19 b33 b40 b91
  have b52 : ¬ v 52 := u5x0 h.g28.c4633 b15 b75 b36 b89
  have b3 : v 3 := u4x0 h.g32.c5789 b71 b78 (neg2 b87)
  have b45 : v 45 := u4x0 h.g23.c4066 b52 b48 b66
  exact u4x4 h.g1.c118 (neg2 b3) (neg2 b45) (neg2 b5) (neg2 b47)

theorem d12020 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 75 ∨ v 91 ∨ v 78 ∨ v 33 ∨ ¬ v 5 ∨ v 71 ∨ v 48 ∨ v 40 ∨ ¬ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b66 : ¬ v 66 := u5x0 h.g41.c7459 b19 b33 b40 b91
  have b82 : ¬ v 82 := u4x0 h.g11.c2140 b19 b20 b69
  have b3 : v 3 := u4x0 h.g32.c5789 b71 b78 (neg2 b87)
  have b52 : ¬ v 52 := u5x0 h.g43.c7734 b20 b75 b82 b48
  have b45 : ¬ v 45 := u4x1 h.g1.c118 (neg2 b3) (neg2 b5) (neg2 b47)
  exact u4x4 h.g23.c4066 b45 b52 b48 b66

theorem d12021 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 61 ∨ ¬ v 5 ∨ v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b71 : ¬ v 71 := u6x0 (d12011 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b78 : ¬ v 78 := u10x0 (d12018 v h) b89 b61 (neg2 b5) b7 b48 b35 (neg2 b34) (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b20 : ¬ v 20 := u14x0 (d12019 v h) b75 (neg2 b29) b91 b78 b89 (neg2 b5) b71 b48 b40 (neg2 b47) (neg2 b6) (neg2 b34) b36
  have b19 : v 19 := u11x0 (d12020 v h) b20 b75 b91 b78 b33 (neg2 b5) b71 b48 b40 (neg2 b47)
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b15 : v 15 := u4x0 h.g10.c1746 b50 b20 b21
  have b43 : ¬ v 43 := u4x1 h.g2.c298 (neg2 b15) (neg2 b19) (neg2 b47)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b64 : v 64 := u4x3 h.g23.c4012 b43 b50 b48
  have b62 : ¬ v 62 := u5x3 h.g22.c3838 (neg2 b85) b36 b40 b70
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b54 : v 54 := u5x2 h.g5.c685 (neg2 b77) b7 b61 b68
  exact u4x4 h.g47.c8290 (neg2 b54) b35 b82 b89

theorem d12022 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ ¬ v 5 ∨ v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b89 : v 89 := u9x0 (d12021 v h) b61 (neg2 b5) b7 b48 b35 (neg2 b34) (neg2 b42) b36
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  have b68 : ¬ v 68 := u4x0 h.g41.c7514 b33 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7136 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b14 : ¬ v 14 := u4x2 h.g2.c230 (neg2 b12) (neg2 b47) (neg2 b49)
  have b13 : ¬ v 13 := u4x3 h.g0.c19 (neg2 b5) (neg2 b12) (neg2 b6)
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6)
  have b52 : ¬ v 52 := u5x0 h.g43.c7734 b20 b75 b82 b48
  have b10 : v 10 := u4x0 h.g8.c1125 b52 b13 b14
  have b24 : v 24 := u4x0 h.g12.c2448 b52 b27 b28
  exact u4x4 h.g1.c160 (neg2 b10) (neg2 b24) (neg2 b12) (neg2 b26)

theorem d12023 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 20 ∨ v 54 ∨ v 3 ∨ v 68 ∨ v 91 ∨ ¬ v 90 ∨ v 7 ∨ v 40 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b52 : ¬ v 52 := u4x2 h.g12.c2349 (neg2 b90) b20 b21
  have b77 : ¬ v 77 := u5x0 h.g11.c1987 b21 b54 b20 b68
  have b57 : ¬ v 57 := u4x2 h.g4.c474 b3 b52 b7
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  exact u4x4 h.g19.c3538 b36 b40 b57 b64

theorem d12024 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 76 ∨ v 54 ∨ v 50 ∨ v 3 ∨ v 91 ∨ v 89 ∨ ¬ v 90 ∨ v 33 ∨ v 7 ∨ v 71 ∨ v 40 ∨ ¬ v 47 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b21 : v 21 := u10x0 (d12023 v h) b20 b54 b3 b68 b91 (neg2 b90) b7 b40 b36
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b83 : ¬ v 83 := u4x0 h.g11.c2167 b20 b19 b69
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b70 : v 70 := u4x3 h.g12.c2356 (neg2 b90) b20 b19
  have b75 : ¬ v 75 := u5x0 h.g10.c1933 b19 b54 b20 b68
  have b78 : v 78 := u4x2 h.g32.c5789 b3 b71 (neg2 b87)
  have b57 : ¬ v 57 := u5x0 h.g33.c6059 b3 b76 b83 (neg2 b87)
  have b43 : v 43 := u4x0 h.g22.c4007 b50 b57 (neg2 b70)
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b15 : v 15 := u5x1 h.g11.c2014 (neg2 b78) b55 b20 b69
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d12025 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b71 : ¬ v 71 := u6x0 (d12011 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b61 : v 61 := u8x0 (d12022 v h) (neg2 b5) b7 b48 b35 (neg2 b34) (neg2 b42) b36
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b89 : ¬ v 89 := u4x0 h.g18.c3462 b33 (neg2 b61) b35
  have b29 : v 29 := u4x0 h.g15.c3057 b33 (neg2 b61) b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3516 b35 b33 (neg2 b61)
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b82 : ¬ v 82 := u4x0 h.g17.c3273 b33 (neg2 b61) b35
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b68 : ¬ v 68 := u4x0 h.g41.c7513 b33 b40 b91
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b3 : ¬ v 3 := u4x0 h.g0.c77 (neg2 b31) (neg2 b6) (neg2 b34)
  have b50 : ¬ v 50 := u5x0 h.g47.c8182 b7 b35 b82 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b20 : v 20 := u15x0 (d12024 v h) b76 b54 b50 b3 b91 b89 (neg2 b90) b33 b7 b71 b40 (neg2 b47) (neg2 b49) b36
  have b19 : ¬ v 19 := u4x1 h.g0.c40 (neg2 b5) (neg2 b6) (neg2 b20)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b78 : v 78 := u4x2 h.g32.c5789 b3 b71 (neg2 b87)
  have b38 : v 38 := u4x2 h.g33.c5795 b3 b71 (neg2 b87)
  have b62 : v 62 := u5x3 h.g11.c2026 (neg2 b78) b15 b19 b69
  have b37 : ¬ v 37 := u4x1 h.g3.c385 (neg2 b30) (neg2 b31) (neg2 b38)
  have b85 : ¬ v 85 := u4x3 h.g29.c4904 (neg2 b62) b36 b76
  exact u4x4 h.g31.c5146 b2 b71 b37 b85

theorem d12026 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 61 ∨ ¬ v 64 ∨ v 5 ∨ v 40 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : v 91 := u5x4 h.g41.c7405 (neg2 b64) b5 b33 b40
  exact u4x4 h.g19.c3516 (neg2 b91) b35 b33 (neg2 b61)

theorem d12027 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 43 ∨ ¬ v 61 ∨ v 69 ∨ v 7 ∨ v 48 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b56 : v 56 := u4x2 h.g19.c3498 (neg2 b91) b35 (neg2 b61)
  exact u5x5 h.g25.c4318 (neg2 b78) b43 (neg2 b56) b48 b69

theorem d12028 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u6x0 (d12011 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u7x0 (d12025 v h) b7 b48 b35 (neg2 b34) (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b57 : ¬ v 57 := u4x0 (d11651 v h) b5 b7 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b61 : v 61 := u5x3 h.g6.c704 (neg2 b77) b7 b5 (neg2 b64)
  have b33 : v 33 := u6x0 (d12026 v h) (neg2 b61) (neg2 b64) b5 b40 b35
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b91 : ¬ v 91 := u7x0 (d12027 v h) b43 (neg2 b61) b69 b7 b48 b35
  have b75 : ¬ v 75 := u5x2 h.g40.c7396 (neg2 b64) b5 b40 b91
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b56 : ¬ v 56 := u5x0 h.g28.c4741 b43 b75 b36 b89
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b41 : v 41 := u5x3 h.g21.c3823 (neg2 b85) b36 b56 b70
  have b90 : v 90 := u4x3 h.g48.c8479 (neg2 b61) b35 b83
  have b14 : v 14 := u7x0 (d11809 v h) (neg2 b90) (neg2 b29) b57 b56 b50 (neg2 b34)
  have b13 : v 13 := u4x1 h.g10.c1690 (neg2 b90) b56 b70
  exact u4x4 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b14) (neg2 b42)

theorem d12029 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b71 : ¬ v 71 := u6x0 (d12011 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b7 : v 7 := u6x0 (d12028 v h) b48 b35 (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b62 : ¬ v 62 := u5x2 (d9326 v h) b48 b41 b36 (neg2 b85)
  have b70 : v 70 := u5x4 h.g22.c3841 (neg2 b85) b36 b40 b41
  have b77 : v 77 := u4x2 h.g45.c8037 (neg2 b70) b48 b41
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b82 : ¬ v 82 := u4x0 h.g6.c839 b5 b62 (neg2 b64)
  have b76 : ¬ v 76 := u4x2 h.g45.c8046 (neg2 b70) b48 b41
  have b54 : ¬ v 54 := u4x0 h.g47.c8290 b35 b82 b89
  have b43 : v 43 := u4x1 h.g30.c4932 (neg2 b63) b76 b36
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b61 : ¬ v 61 := u6x1 (d12026 v h) b33 (neg2 b64) b5 b40 b35
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b28 : v 28 := u4x1 h.g13.c2631 (neg2 b77) b54 b61
  have b14 : v 14 := u4x1 h.g9.c1335 (neg2 b77) b54 b61
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b87 : v 87 := u4x3 h.g39.c7162 b19 b33 b40
  have b73 : v 73 := u4x1 h.g42.c7632 b20 b41 b48
  have b88 : v 88 := u4x3 h.g39.c7189 b26 b33 b40
  have b81 : v 81 := u6x4 (d8725 v h) (neg2 b73) (neg2 b14) (neg2 b42) (neg2 b28) (neg2 b87)
  exact u4x4 (d9038 v h) (neg2 b81) b36 (neg2 b85) (neg2 b88)

theorem d12030 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b47 : v 47 := u5x0 (d12007 v h) b35 (neg2 b34) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b48 : v 48 := u5x0 (d12029 v h) b35 (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c418 (neg2 b47) (neg2 b34) (neg2 b48)
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b61 : ¬ v 61 := u6x1 (d12026 v h) b33 (neg2 b64) b5 b40 b35
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  exact u4x4 h.g6.c705 (neg2 b77) b7 b5 b61

theorem d12031 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 61 ∨ ¬ v 64 ∨ v 40 ∨ v 33 ∨ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b77 : ¬ v 77 := u4x0 h.g6.c705 b7 b5 b61
  exact u4x4 (d11588 v h) (neg2 b85) (neg2 b64) b36 b77

theorem d12032 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 40 ∨ v 33 ∨ v 41 ∨ v 7 ∨ v 48 ∨ ¬ v 35 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b43 : v 43 := u4x2 (d11590 v h) (neg2 b64) b36 b77
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b71 : ¬ v 71 := u7x0 (d10768 v h) b54 b7 b41 b33 b29 b36
  have b78 : ¬ v 78 := u4x2 (d11569 v h) (neg2 b64) b62 b55
  exact u4x4 h.g45.c8057 b7 b71 b78 (neg2 b91)

theorem d12033 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 54 ∨ ¬ v 77 ∨ v 69 ∨ v 40 ∨ v 33 ∨ v 7 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b89 : v 89 := u4x3 h.g28.c4705 (neg2 b54) b29 b36
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b62 : ¬ v 62 := u4x0 h.g40.c7352 b40 b33 (neg2 b89)
  exact u5x5 h.g16.c3160 (neg2 b78) b29 b33 b62 b69

theorem d12034 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 40 ∨ v 33 ∨ v 41 ∨ v 7 ∨ v 48 ∨ ¬ v 35 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u9x0 (d12032 v h) b40 b33 b41 b7 b48 (neg2 b35) (neg2 b49) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b50 : ¬ v 50 := u5x2 h.g5.c695 (neg2 b77) b7 b61 (neg2 b64)
  have b54 : v 54 := u4x2 h.g5.c687 (neg2 b77) b7 b61
  have b29 : v 29 := u8x0 (d12033 v h) (neg2 b54) (neg2 b77) b69 b40 b33 b7 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g23.c4013 b43 b50 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3976 b41 b40 b70
  have b85 : ¬ v 85 := u5x0 h.g22.c3841 b36 b40 b41 b70
  have b89 : ¬ v 89 := u4x0 h.g22.c3949 b40 b41 b70
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b82 : ¬ v 82 := u4x0 h.g17.c3268 b33 b62 b69
  have b56 : ¬ v 56 := u5x2 h.g25.c4312 (neg2 b78) b43 b62 b69
  have b55 : v 55 := u4x3 (d11569 v h) (neg2 b64) b62 (neg2 b78)
  have b76 : ¬ v 76 := u5x2 h.g44.c7824 (neg2 b55) b41 b82 b48
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b91 : v 91 := u6x1 (d9471 v h) b33 b40 b90 (neg2 b75) (neg2 b55)
  exact u5x5 h.g8.c1064 (neg2 b91) b7 b56 b63 (neg2 b64)

theorem d12035 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 33 ∨ v 41 ∨ v 7 ∨ v 48 ∨ ¬ v 35 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b77 : v 77 := u9x0 (d12032 v h) b40 b33 b41 b7 b48 (neg2 b35) (neg2 b49) b36
  have b61 : v 61 := u9x0 (d12034 v h) b40 b33 b41 b7 b48 (neg2 b35) (neg2 b49) b36
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b82 : ¬ v 82 := u4x0 h.g17.c3271 b33 (neg2 b61) b69
  have b70 : v 70 := u4x3 h.g22.c3976 (neg2 b90) b41 b40
  have b50 : ¬ v 50 := u5x0 h.g46.c8173 b7 (neg2 b77) b82 b89
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b78 : ¬ v 78 := u5x0 h.g16.c3163 b29 b33 (neg2 b61) b69
  exact u4x4 h.g45.c8065 b7 (neg2 b77) b78 b85

theorem d12036 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 77 ∨ v 47 ∨ v 33 ∨ v 41 ∨ v 7 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b57 : ¬ v 57 := u6x0 (d10721 v h) (neg2 b78) b7 b29 b41 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b64 : v 64 := u4x3 h.g15.c3052 b29 b33 b57
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b62 : v 62 := u4x1 (d11569 v h) (neg2 b64) (neg2 b78) b55
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  exact u4x4 h.g29.c4903 (neg2 b62) b36 b76 b90

theorem d12037 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 43 ∨ v 47 ∨ v 41 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b69 : v 69 := u5x4 h.g25.c4327 (neg2 b78) b43 b47 b48
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b62 : v 62 := u4x1 (d11727 v h) (neg2 b64) (neg2 b78) (neg2 b50)
  exact u4x4 h.g29.c4905 (neg2 b62) b36 b76 b43

theorem d12038 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 47 ∨ v 33 ∨ v 41 ∨ v 7 ∨ v 48 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 49 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u8x0 (d12036 v h) (neg2 b77) b47 b33 b41 b7 b48 b36
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b78 : ¬ v 78 := u6x0 (d12037 v h) b43 b47 b41 b48 b36
  have b5 : v 5 := u4x0 h.g38.c7104 b33 b78 b47
  have b85 : v 85 := u4x3 h.g45.c8065 b7 (neg2 b77) b78
  have b56 : v 56 := u8x2 (d11983 v h) (neg2 b85) (neg2 b5) b70 b33 b47 (neg2 b6) b36
  have b62 : ¬ v 62 := u5x2 (d9326 v h) b48 b41 b36 (neg2 b85)
  have b55 : ¬ v 55 := u5x2 h.g21.c3832 (neg2 b85) b36 b41 b70
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b84 : ¬ v 84 := u5x0 h.g7.c875 b7 b55 b62 (neg2 b64)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  exact u5x5 h.g41.c7500 (neg2 b68) b33 (neg2 b75) b84 b47

theorem d12039 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 77 ∨ v 47 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  exact u4x4 (d11590 v h) (neg2 b64) b36 b43 b77

theorem d12040 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ v 36 ∨ v 41 ∨ v 7 ∨ v 48 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u10x0 (d12038 v h) b47 b33 b41 b7 b48 (neg2 b35) (neg2 b6) (neg2 b49) b36
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7374 b47 b33 b83
  have b89 : ¬ v 89 := u4x0 h.g18.c3457 b33 b63 b70
  have b43 : v 43 := u5x0 (d12039 v h) b77 b47 b48 b36
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b50 : ¬ v 50 := u4x1 (d11715 v h) b89 b29 b36
  have b54 : ¬ v 54 := u4x0 h.g28.c4705 b29 b36 b89
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b71 : ¬ v 71 := u7x0 (d10768 v h) b54 b7 b41 b33 b29 b36
  have b91 : v 91 := u4x1 (d11709 v h) (neg2 b64) b36 b29
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b56 : v 56 := u4x2 h.g8.c1065 (neg2 b91) b7 b63
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  exact u4x4 h.g24.c4246 (neg2 b75) b47 b48 b68

theorem d12041 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : v 35 := u4x0 (d12030 v h) (neg2 b34) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g4.c420 (neg2 b34) (neg2 b35) (neg2 b49)
  have b40 : v 40 := u8x0 (d12035 v h) b33 b41 b7 b48 (neg2 b35) (neg2 b49) b36
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  exact u9x9 (d12040 v h) b47 b33 b36 b41 b7 b48 (neg2 b35) (neg2 b6) (neg2 b49)

theorem d12042 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : v 49 := u4x0 (d11909 v h) (neg2 b34) b36 (neg2 b42)
  have b6 : v 6 := u4x0 (d11970 v h) (neg2 b34) (neg2 b42) b36
  have b35 : v 35 := u4x0 (d12030 v h) (neg2 b34) (neg2 b42) b36
  have b48 : ¬ v 48 := u4x1 h.g4.c420 (neg2 b34) (neg2 b35) (neg2 b49)
  have b7 : ¬ v 7 := u4x2 h.g0.c84 (neg2 b6) (neg2 b34) (neg2 b35)
  have b41 : ¬ v 41 := u4x1 h.g3.c399 (neg2 b34) (neg2 b35) (neg2 b42)
  have b33 : v 33 := u4x0 (d12041 v h) (neg2 b34) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c82 (neg2 b33) (neg2 b6) (neg2 b34)
  have b40 : ¬ v 40 := u4x1 h.g3.c398 (neg2 b33) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b71 : v 71 := u4x1 h.g38.c7092 b5 b40 b47
  have b75 : ¬ v 75 := u4x1 h.g38.c7101 b5 b40 b47
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b61 : v 61 := u4x1 (d11614 v h) (neg2 b71) b5 b7
  have b55 : ¬ v 55 := u4x0 h.g44.c7821 b41 b75 b48
  have b77 : v 77 := u5x2 h.g40.c7389 (neg2 b64) b5 b40 b47
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b29 : v 29 := u5x1 h.g16.c3145 (neg2 b78) b55 (neg2 b61) b69
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12043 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8055 b48 b34 b41
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  have b54 : ¬ v 54 := u4x0 h.g43.c7812 b34 b41 b48
  have b68 : ¬ v 68 := u4x0 h.g45.c8001 b34 b41 b48
  have b55 : ¬ v 55 := u4x0 h.g44.c7839 b41 b34 b48
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b90 : ¬ v 90 := u6x0 (d10407 v h) b34 (neg2 b35) (neg2 b42) b41 b70
  have b85 : ¬ v 85 := u5x0 h.g21.c3823 b36 b56 b41 b70
  have b71 : ¬ v 71 := u5x0 h.g20.c3634 b36 b54 b41 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b5 : v 5 := u4x0 h.g38.c7084 b71 b78 b85
  have b7 : v 7 := u4x0 h.g45.c8056 b71 b78 b85
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  have b63 : v 63 := u10x3 (d10709 v h) (neg2 b35) (neg2 b7) b34 b71 b41 b85 (neg2 b42) (neg2 b5) b70
  exact u7x7 (d10702 v h) (neg2 b4) b90 (neg2 b7) b76 (neg2 b63) (neg2 b42) (neg2 b5)

theorem d12045 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 32 ∨ ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u4x4 h.g38.c7083 (neg2 b70) b46 b32 b39

theorem d12046 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 35 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u4x4 h.g42.c7569 (neg2 b70) b47 b33 b40

theorem d12047 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  exact u6x6 (d11533 v h) b36 b33 b41 (neg2 b7) (neg2 b40) (neg2 b48)

theorem d12048 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 7 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u6x0 (d12047 v h) (neg2 b7) b41 (neg2 b35) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b5 : ¬ v 5 := u6x0 (d12046 v h) (neg2 b6) (neg2 b7) (neg2 b48) (neg2 b35) (neg2 b42)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b33 : v 33 := u4x1 h.g38.c7108 b5 b40 b85
  have b43 : v 43 := u4x2 (d11696 v h) (neg2 b64) b36 (neg2 b71)
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b61 : v 61 := u4x3 (d11734 v h) (neg2 b71) (neg2 b64) b5
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b29 : v 29 := u4x1 h.g29.c4894 (neg2 b61) b36 b90
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b63 : ¬ v 63 := u10x1 (d10598 v h) (neg2 b33) (neg2 b35) b41 b49 (neg2 b43) (neg2 b42) b36 (neg2 b29) b5
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b78 : ¬ v 78 := u4x3 (d11737 v h) (neg2 b64) b62 b5
  have b89 : ¬ v 89 := u4x0 h.g8.c1028 b5 b63 (neg2 b64)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b56 : ¬ v 56 := u5x0 h.g47.c8335 b49 (neg2 b77) b82 b89
  have b39 : ¬ v 39 := u6x0 (d10414 v h) b85 b78 (neg2 b7) (neg2 b35) (neg2 b42)
  have b28 : v 28 := u4x1 h.g15.c3009 (neg2 b91) b56 b63
  have b67 : v 67 := u4x3 h.g20.c3625 b39 b40 b41
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b22 : ¬ v 22 := u4x0 h.g2.c321 (neg2 b29) (neg2 b28) (neg2 b35)
  exact u5x5 h.g12.c2492 (neg2 b71) b22 b26 b27 (neg2 b67)

theorem d12049 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ v 71 ∨ ¬ v 85 ∨ ¬ v 64 ∨ v 40 ∨ ¬ v 7 ∨ ¬ v 48 ∨ v 41 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u4x1 (d11672 v h) (neg2 b64) b5 (neg2 b85)
  have b63 : v 63 := u4x1 (d11553 v h) (neg2 b64) b5 (neg2 b85)
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  exact u4x4 h.g25.c4281 (neg2 b77) b49 b54 (neg2 b63)

theorem d12050 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u6x0 (d12047 v h) (neg2 b7) b41 (neg2 b35) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b85 : v 85 := u6x0 (d12048 v h) (neg2 b7) b41 (neg2 b35) (neg2 b42) b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b5 : v 5 := u10x0 (d12049 v h) (neg2 b77) b71 (neg2 b85) (neg2 b64) b40 (neg2 b7) (neg2 b48) b41 b34
  have b33 : ¬ v 33 := u4x1 h.g0.c83 (neg2 b5) (neg2 b7) (neg2 b35)
  have b6 : ¬ v 6 := u6x1 (d12046 v h) (neg2 b5) (neg2 b7) (neg2 b48) (neg2 b35) (neg2 b42)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  have b56 : v 56 := u4x1 (d11560 v h) (neg2 b64) (neg2 b85) b6
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  exact u4x4 h.g47.c8337 (neg2 b56) b49 (neg2 b77) b82

theorem d12051 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 40 ∨ ¬ v 85 ∨ v 7 ∨ ¬ v 70 ∨ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b91 : v 91 := u5x4 h.g44.c7891 (neg2 b64) b6 b34 b41
  have b56 : v 56 := u4x1 (d11560 v h) (neg2 b64) (neg2 b85) b6
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b84 : ¬ v 84 := u4x2 h.g45.c8060 b7 b71 (neg2 b91)
  have b78 : v 78 := u4x2 h.g45.c8057 b7 b71 (neg2 b91)
  have b89 : v 89 := u4x3 h.g43.c7810 (neg2 b54) b34 b41
  have b83 : ¬ v 83 := u4x0 h.g17.c3292 b34 (neg2 b54) b69
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b57 : ¬ v 57 := u5x0 h.g48.c8363 b7 (neg2 b77) b83 (neg2 b91)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b47 : v 47 := u6x0 (d8913 v h) b40 (neg2 b55) b84 b36 (neg2 b85)
  have b43 : v 43 := u4x0 h.g23.c4016 (neg2 b56) b57 (neg2 b70)
  have b68 : v 68 := u4x3 h.g21.c3760 (neg2 b75) b40 b41
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  exact u4x4 h.g41.c7514 (neg2 b68) b33 b40 (neg2 b89)

theorem d12052 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 73 ∨ v 19 ∨ v 75 ∨ ¬ v 6 ∨ ¬ v 77 ∨ v 69 ∨ ¬ v 85 ∨ v 7 ∨ ¬ v 48 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u4x1 h.g28.c4743 (neg2 b56) b75 b36
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b84 : ¬ v 84 := u4x2 h.g45.c8061 b7 b71 b49
  have b20 : v 20 := u5x3 h.g11.c2122 (neg2 b82) b19 b55 b69
  have b59 : ¬ v 59 := u4x2 h.g11.c2137 (neg2 b82) b19 b69
  have b45 : v 45 := u4x1 h.g34.c6420 (neg2 b70) (neg2 b73) b84
  have b15 : ¬ v 15 := u4x0 h.g2.c299 (neg2 b43) (neg2 b20) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b52 : ¬ v 52 := u5x0 h.g28.c4634 b15 b75 b36 (neg2 b85)
  exact u4x4 h.g4.c471 b3 b52 b59 b7

theorem d12053 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 5 ∨ ¬ v 85 ∨ v 7 ∨ ¬ v 48 ∨ v 41 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b6 : v 6 := u8x0 (d12051 v h) b40 (neg2 b85) b7 (neg2 b70) b41 b34 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b33 : v 33 := u4x2 h.g42.c7569 (neg2 b70) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b50 : ¬ v 50 := u4x1 (d11719 v h) b75 (neg2 b85) b36
  have b19 : ¬ v 19 := u7x0 (d11220 v h) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)
  have b73 : v 73 := u4x1 h.g39.c7146 b19 b40 b47
  have b56 : ¬ v 56 := u12x0 (d12052 v h) (neg2 b73) b19 b75 (neg2 b6) (neg2 b77) b69 (neg2 b85) b7 (neg2 b48) (neg2 b35) b36
  have b57 : ¬ v 57 := u4x0 (d11563 v h) (neg2 b85) b56 b7
  have b63 : v 63 := u4x1 (d11561 v h) (neg2 b64) (neg2 b85) b56
  have b43 : v 43 := u4x0 h.g22.c4007 b50 b57 (neg2 b70)
  have b49 : v 49 := u4x1 h.g25.c4299 (neg2 b77) b47 (neg2 b63)
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12054 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ ¬ v 85 ∨ v 7 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b69 : ¬ v 69 := u4x0 h.g45.c8026 b41 b34 b91
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b57 : v 57 := u4x2 h.g23.c4025 b43 b47 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b55 : v 55 := u4x2 h.g7.c879 (neg2 b84) b7 (neg2 b57)
  have b90 : v 90 := u5x4 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b83
  exact u4x4 h.g44.c7829 (neg2 b55) b41 (neg2 b76) (neg2 b90)

theorem d12055 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 85 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b40 : v 40 := u9x0 (d12053 v h) (neg2 b5) (neg2 b85) b7 (neg2 b48) b41 (neg2 b35) b34 b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b47 : v 47 := u9x0 (d12054 v h) b33 (neg2 b85) b7 (neg2 b70) b41 (neg2 b35) b34 b36
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b50 : ¬ v 50 := u4x0 (d11578 v h) (neg2 b85) b6 b7
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  exact u4x4 h.g47.c8337 (neg2 b56) b49 (neg2 b77) b82

theorem d12056 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 85 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u6x0 (d12055 v h) (neg2 b85) b41 (neg2 b35) (neg2 b42) b36
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b47 : v 47 := u9x0 (d12054 v h) b33 (neg2 b85) b7 (neg2 b70) b41 (neg2 b35) b34 b36
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b84 : ¬ v 84 := u4x2 h.g45.c8061 b7 b71 b49
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  have b55 : ¬ v 55 := u5x4 (d9469 v h) b41 b84 b33 (neg2 b76)
  have b43 : v 43 := u5x1 h.g25.c4307 (neg2 b78) b55 (neg2 b63) (neg2 b70)
  have b77 : v 77 := u9x0 (d11509 v h) b84 b33 b5 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)
  have b56 : ¬ v 56 := u4x2 h.g25.c4290 (neg2 b77) b49 (neg2 b63)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b69 : ¬ v 69 := u5x4 h.g21.c3824 (neg2 b85) b36 b56 b41
  exact u4x4 h.g17.c3301 (neg2 b83) b34 b33 b69

theorem d12057 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b5 : ¬ v 5 := u6x0 (d12055 v h) (neg2 b85) b41 (neg2 b35) (neg2 b42) b36
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b40 : ¬ v 40 := u6x0 (d12056 v h) (neg2 b85) b41 (neg2 b35) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b49 : v 49 := u5x1 h.g25.c4280 (neg2 b77) b54 (neg2 b63) (neg2 b70)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b33 : ¬ v 33 := u4x0 h.g3.c419 (neg2 b47) (neg2 b35) (neg2 b49)
  have b50 : v 50 := u4x1 h.g23.c4010 b43 (neg2 b63) (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  exact u5x5 h.g46.c8173 (neg2 b50) b7 (neg2 b77) b82 b89

theorem d12058 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 40 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b47 : v 47 := u4x1 h.g42.c7569 (neg2 b70) b33 b40
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d12059 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 77 ∨ v 40 ∨ v 85 ∨ v 7 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  exact u6x6 (d10733 v h) (neg2 b62) b84 b40 (neg2 b71) b34 b36

theorem d12060 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 47 ∨ ¬ v 78 ∨ v 84 ∨ ¬ v 77 ∨ v 40 ∨ v 7 ∨ ¬ v 70 ∨ v 41 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b43 : v 43 := u4x1 h.g31.c5124 (neg2 b70) (neg2 b71) b84
  have b62 : ¬ v 62 := u6x0 (d10733 v h) b84 b40 (neg2 b71) b34 b36
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b50 : ¬ v 50 := u4x3 (d11727 v h) (neg2 b64) b62 (neg2 b78)
  have b57 : ¬ v 57 := u4x0 (d11629 v h) (neg2 b71) b90 b36
  have b29 : v 29 := u4x0 h.g15.c3035 b50 b57 (neg2 b68)
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b56 : ¬ v 56 := u5x0 h.g47.c8336 b49 (neg2 b77) b82 (neg2 b91)
  exact u4x4 h.g8.c1065 (neg2 b91) b7 b56 b63

theorem d12061 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 40 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x0 (d12057 v h) b41 (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : ¬ v 84 := u4x2 h.g45.c8068 b7 (neg2 b77) b85
  have b78 : v 78 := u4x2 h.g45.c8065 b7 (neg2 b77) b85
  have b5 : v 5 := u7x0 (d12059 v h) (neg2 b77) b40 b85 b7 b34 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c124 (neg2 b5) (neg2 b6) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b71 : ¬ v 71 := u12x0 (d12060 v h) b47 (neg2 b78) b84 (neg2 b77) b40 b7 (neg2 b70) b41 (neg2 b35) b34 b36
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b4 : ¬ v 4 := u4x0 h.g1.c122 (neg2 b46) (neg2 b6) (neg2 b48)
  have b39 : v 39 := u4x2 h.g35.c6460 b4 b32 b85
  have b81 : ¬ v 81 := u4x2 h.g35.c6457 b4 b32 b85
  have b91 : v 91 := u5x4 h.g37.c6913 (neg2 b64) b4 b32 b84
  have b88 : ¬ v 88 := u5x4 h.g37.c6914 (neg2 b64) b4 b32 b84
  have b49 : ¬ v 49 := u4x3 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42)
  have b28 : v 28 := u4x0 h.g46.c8147 (neg2 b77) b81 (neg2 b91)
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b26 : ¬ v 26 := u4x0 h.g3.c335 (neg2 b33) (neg2 b28) (neg2 b35)
  have b56 : v 56 := u4x2 h.g8.c1065 (neg2 b91) b7 b63
  have b50 : ¬ v 50 := u5x2 h.g8.c1073 (neg2 b91) b7 b63 (neg2 b64)
  have b82 : v 82 := u4x3 h.g47.c8337 (neg2 b56) b49 (neg2 b77)
  have b43 : v 43 := u4x1 h.g28.c4743 (neg2 b56) b75 b36
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b76 : v 76 := u5x2 h.g40.c7332 (neg2 b62) b40 (neg2 b82) b47
  have b60 : ¬ v 60 := u4x2 h.g14.c2785 (neg2 b82) b26 b69
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b54 : ¬ v 54 := u4x1 h.g16.c3125 b32 b60 (neg2 b68)
  have b53 : v 53 := u4x1 h.g4.c497 b4 b60 (neg2 b64)
  have b29 : v 29 := u4x1 h.g27.c4570 b22 b36 b88
  have b57 : ¬ v 57 := u5x3 h.g5.c689 (neg2 b77) b7 b54 (neg2 b64)
  have b89 : v 89 := u5x4 h.g28.c4657 (neg2 b53) b22 b75 (neg2 b78)
  have b67 : ¬ v 67 := u4x3 h.g12.c2396 b22 (neg2 b53) b57
  have b19 : ¬ v 19 := u7x0 (d11220 v h) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)
  have b21 : v 21 := u4x3 h.g12.c2325 (neg2 b89) b19 b63
  have b18 : v 18 := u4x0 h.g10.c1810 b19 b60 b67
  exact u4x4 h.g2.c291 (neg2 b18) (neg2 b39) (neg2 b21) (neg2 b42)

theorem d12062 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x0 (d12057 v h) b41 (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : v 64 := u4x3 h.g19.c3544 b36 b40 b41
  have b33 : v 33 := u5x0 (d12058 v h) b40 (neg2 b6) b85 (neg2 b48)
  have b77 : ¬ v 77 := u6x0 (d12061 v h) b40 b41 (neg2 b35) (neg2 b42) b36
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b57 : ¬ v 57 := u4x3 h.g8.c1086 (neg2 b91) b7 b5
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b89 : ¬ v 89 := u5x4 h.g40.c7388 (neg2 b64) b5 b77 b40
  have b50 : ¬ v 50 := u4x1 (d11715 v h) b89 b29 b36
  have b68 : ¬ v 68 := u4x3 h.g15.c3035 b29 b50 b57
  exact u5x5 h.g20.c3652 (neg2 b71) b36 b40 b41 b68

theorem d12063 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 62 ∨ v 33 ∨ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b54 : ¬ v 54 := u4x0 h.g43.c7811 b34 b41 (neg2 b90)
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  exact u5x5 h.g20.c3634 (neg2 b71) b36 b54 b41 b68

theorem d12064 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 84 ∨ v 57 ∨ ¬ v 62 ∨ v 82 ∨ v 5 ∨ v 49 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 40 ∨ v 7 ∨ ¬ v 48 ∨ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b43 : v 43 := u4x3 h.g29.c4905 (neg2 b62) b36 b76
  have b27 : v 27 := u4x0 h.g43.c7676 b34 b41 (neg2 b90)
  have b13 : v 13 := u4x0 h.g42.c7622 b34 b41 (neg2 b90)
  have b77 : v 77 := u9x0 (d11509 v h) b84 b33 b5 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g3.c362 (neg2 b43) (neg2 b27) (neg2 b48)
  have b8 : ¬ v 8 := u4x0 h.g1.c215 (neg2 b43) (neg2 b13) (neg2 b48)
  have b50 : ¬ v 50 := u5x0 h.g47.c8175 b7 (neg2 b77) b82 b49
  have b28 : v 28 := u4x3 h.g12.c2388 b22 b50 b57
  have b14 : v 14 := u4x3 h.g8.c1092 b8 b50 b57
  exact u4x4 h.g1.c168 (neg2 b13) (neg2 b27) (neg2 b14) (neg2 b28)

theorem d12065 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 55 ∨ v 84 ∨ v 82 ∨ ¬ v 78 ∨ v 5 ∨ v 49 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 40 ∨ v 7 ∨ ¬ v 48 ∨ v 41 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b64 : ¬ v 64 := u5x0 h.g40.c7400 b5 b33 b84 (neg2 b89)
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b43 : v 43 := u5x1 h.g25.c4307 (neg2 b78) b55 (neg2 b63) (neg2 b70)
  have b77 : ¬ v 77 := u5x2 h.g47.c8175 (neg2 b50) b7 b82 b49
  exact u9x9 (d11509 v h) b77 b84 b33 b5 (neg2 b47) (neg2 b43) b41 (neg2 b40) (neg2 b48)

theorem d12066 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : v 40 := u5x0 (d12062 v h) b41 (neg2 b35) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x0 (d12057 v h) b41 (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b78 : v 78 := u4x2 h.g38.c7102 b5 b33 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b57 : ¬ v 57 := u4x0 (d11652 v h) (neg2 b78) b5 b7
  have b71 : ¬ v 71 := u6x0 (d12063 v h) (neg2 b62) b33 b41 b34 b36
  have b84 : ¬ v 84 := u4x2 h.g45.c8059 b7 b71 b85
  have b76 : v 76 := u15x0 (d12064 v h) b84 b57 (neg2 b62) b82 b5 b49 (neg2 b47) b33 (neg2 b40) b7 (neg2 b48) b41 b34 b36
  have b55 : ¬ v 55 := u5x4 (d9469 v h) b41 b84 b33 (neg2 b76)
  have b89 : ¬ v 89 := u14x0 (d12065 v h) b55 b84 b82 (neg2 b78) b5 b49 (neg2 b47) b33 (neg2 b40) b7 (neg2 b48) b41 b36
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b83 : ¬ v 83 := u5x2 (d10180 v h) b89 (neg2 b76) b34 b41
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b32 : v 32 := u4x0 h.g16.c3140 b33 b34 (neg2 b68)
  have b61 : ¬ v 61 := u4x0 h.g40.c7318 b33 b83 b90
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b77 : ¬ v 77 := u5x0 h.g25.c4277 b49 b54 b61 (neg2 b70)
  exact u6x6 (d11475 v h) b39 b85 b71 b77 (neg2 b6) (neg2 b48)

theorem d12067 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12043 v h) b41 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b7 : ¬ v 7 := u5x0 (d12050 v h) b41 (neg2 b35) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x0 (d12057 v h) b41 (neg2 b35) (neg2 b42) b36
  have b40 : v 40 := u5x0 (d12062 v h) b41 (neg2 b35) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b47 : ¬ v 47 := u5x0 (d12066 v h) b41 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u4x3 h.g42.c7563 (neg2 b70) b47 b33
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b62 : ¬ v 62 := u6x1 (d12063 v h) (neg2 b71) b33 b41 b34 b36
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b49 : v 49 := u5x1 h.g26.c4484 (neg2 b84) b47 b62 (neg2 b70)
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b68 : v 68 := u5x4 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  exact u4x4 h.g15.c3041 b29 b50 b34 (neg2 b68)

theorem d12068 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ ¬ v 84 ∨ ¬ v 71 ∨ v 7 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b68 : ¬ v 68 := u4x3 h.g18.c3464 (neg2 b89) b33 b34
  have b61 : ¬ v 61 := u4x0 h.g40.c7319 b33 b83 (neg2 b89)
  exact u5x5 h.g20.c3637 (neg2 b71) b36 (neg2 b55) b61 b68

theorem d12069 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 71 ∨ v 7 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b62 : v 62 := u9x0 (d12068 v h) (neg2 b84) (neg2 b71) b7 b33 (neg2 b40) (neg2 b41) b34 b36
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b55 : ¬ v 55 := u5x2 h.g20.c3640 (neg2 b71) b36 (neg2 b62) b68
  have b54 : v 54 := u5x2 h.g20.c3631 (neg2 b71) b36 (neg2 b62) b68
  have b6 : v 6 := u4x3 h.g7.c882 (neg2 b84) b7 b55
  have b82 : v 82 := u4x2 h.g43.c7805 (neg2 b54) b34 (neg2 b90)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u4x4 h.g38.c7105 b5 b33 (neg2 b82) b85

theorem d12070 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 84 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b48 : v 48 := u5x1 h.g45.c8048 (neg2 b70) b34 b84 (neg2 b90)
  have b47 : v 47 := u4x1 h.g42.c7563 (neg2 b70) b33 b84
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d12071 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 71 ∨ v 7 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b84 : ¬ v 84 := u8x0 (d12069 v h) (neg2 b71) b7 b33 (neg2 b40) (neg2 b41) b34 b36
  have b90 : ¬ v 90 := u6x0 (d12070 v h) b84 b33 (neg2 b40) (neg2 b41) b34
  have b57 : ¬ v 57 := u4x0 (d11629 v h) (neg2 b71) b90 b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b89 : ¬ v 89 := u6x2 (d9807 v h) (neg2 b42) (neg2 b35) (neg2 b40) (neg2 b41) b70
  have b50 : ¬ v 50 := u4x1 (d11732 v h) (neg2 b71) b89 b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3521 b36 b50 b57
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  exact u4x4 (d11613 v h) b61 (neg2 b71) b7 b54

theorem d12072 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 7 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u8x0 (d12069 v h) (neg2 b71) b7 b33 (neg2 b40) (neg2 b41) b34 b36
  have b48 : v 48 := u7x0 (d12071 v h) (neg2 b71) b7 (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b47 : ¬ v 47 := u4x1 h.g4.c439 (neg2 b40) (neg2 b41) (neg2 b48)
  exact u4x4 h.g42.c7563 (neg2 b70) b47 b33 b84

theorem d12073 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 84 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b90 : ¬ v 90 := u6x0 (d12070 v h) b84 b33 (neg2 b40) (neg2 b41) b34
  have b70 : ¬ v 70 := u4x0 h.g42.c7563 b47 b33 b84
  have b68 : ¬ v 68 := u4x0 h.g41.c7509 b33 b84 b47
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b89 : ¬ v 89 := u6x2 (d9807 v h) (neg2 b42) (neg2 b35) (neg2 b40) (neg2 b41) b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b64 : v 64 := u4x3 h.g19.c3520 b36 b50 b57
  have b6 : v 6 := u5x1 h.g44.c7887 (neg2 b64) b34 b84 b48
  have b5 : v 5 := u5x1 h.g40.c7401 (neg2 b64) b33 b84 b47
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12074 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 50 ∨ v 48 ∨ v 49 ∨ v 84 ∨ v 7 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b90 : ¬ v 90 := u6x0 (d12070 v h) b84 b33 (neg2 b40) (neg2 b41) b34
  have b69 : ¬ v 69 := u4x3 h.g19.c3521 b36 b50 b57
  have b64 : v 64 := u4x3 h.g19.c3520 b36 b50 b57
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b6 : v 6 := u5x1 h.g44.c7887 (neg2 b64) b34 b84 b48
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b76 : ¬ v 76 := u5x0 h.g24.c4251 b48 b54 b61 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b63 : ¬ v 63 := u5x0 h.g49.c8515 b49 b76 b83 b90
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  exact u5x5 h.g8.c1081 (neg2 b91) b7 b5 b63 b70

theorem d12075 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 68 ∨ v 48 ∨ v 49 ∨ v 90 ∨ v 7 ∨ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : v 5 := u5x4 (d10379 v h) (neg2 b57) b68 b7 b49
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b83 : ¬ v 83 := u4x2 h.g42.c7584 b6 (neg2 b76) b48
  have b56 : ¬ v 56 := u4x2 h.g25.c4266 (neg2 b76) b48 b49
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8362 (neg2 b57) b7 b83 b90
  have b91 : ¬ v 91 := u4x0 h.g8.c1071 b7 b56 b6
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  exact u4x4 h.g17.c3274 (neg2 b82) b33 b34 b69

theorem d12076 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 7 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u6x0 (d12072 v h) b7 (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b90 : ¬ v 90 := u6x0 (d12070 v h) b84 b33 (neg2 b40) (neg2 b41) b34
  have b47 : v 47 := u6x0 (d12073 v h) b84 (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b89 : ¬ v 89 := u6x2 (d9807 v h) (neg2 b42) (neg2 b35) (neg2 b40) (neg2 b41) b70
  have b57 : ¬ v 57 := u11x0 (d12075 v h) b68 b48 b49 b90 b7 b33 (neg2 b40) (neg2 b41) b34 b36
  have b50 : v 50 := u11x1 (d12074 v h) b57 b48 b49 b84 b7 b33 (neg2 b40) (neg2 b41) b34 b36
  have b6 : v 6 := u4x2 (d11674 v h) (neg2 b50) (neg2 b78) b7
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b61 : v 61 := u5x3 h.g5.c642 (neg2 b75) b5 (neg2 b50) b7
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b82 : ¬ v 82 := u5x3 h.g40.c7312 (neg2 b61) b33 (neg2 b75) b90
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  exact u4x4 h.g43.c7806 (neg2 b54) b34 b82 b48

theorem d12077 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b71 : ¬ v 71 := u6x0 (d12072 v h) b7 (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x0 (d12076 v h) b7 (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g45.c8059 b7 b71 (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b47 : ¬ v 47 := u4x1 h.g4.c440 (neg2 b40) (neg2 b42) (neg2 b49)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b64 : v 64 := u4x3 h.g23.c4030 b43 b47 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4031 b43 b47 b48
  have b77 : v 77 := u4x3 (d11590 v h) (neg2 b64) b36 b43
  have b89 : ¬ v 89 := u6x2 (d9807 v h) (neg2 b42) (neg2 b35) (neg2 b40) (neg2 b41) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b50 : ¬ v 50 := u5x0 h.g47.c8176 b7 (neg2 b77) (neg2 b84) b89
  have b57 : ¬ v 57 := u5x0 h.g48.c8365 b7 (neg2 b77) (neg2 b84) b90
  have b69 : ¬ v 69 := u4x3 h.g19.c3521 b36 b50 b57
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b61 : ¬ v 61 := u5x1 (d10977 v h) b34 b69 b33 b70
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  exact u4x4 h.g5.c687 (neg2 b77) b7 b54 b61

theorem d12078 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 29 ∨ v 64 ∨ v 47 ∨ ¬ v 84 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  exact u4x4 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35) (neg2 b49)

theorem d12079 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 84 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : v 7 := u5x0 (d12077 v h) (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g38.c7104 b5 b33 b47
  have b82 : ¬ v 82 := u4x2 h.g38.c7107 b5 b33 b47
  have b64 : ¬ v 64 := u4x1 (d11677 v h) (neg2 b78) b5 b6
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b48 : v 48 := u6x0 (d12078 v h) (neg2 b29) b64 b47 (neg2 b84) (neg2 b35)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b50 : v 50 := u4x1 h.g19.c3523 b36 (neg2 b62) b64
  have b90 : ¬ v 90 := u5x4 h.g43.c7697 (neg2 b50) b6 b34 b82
  have b89 : v 89 := u5x4 h.g43.c7696 (neg2 b50) b6 b34 b82
  have b76 : v 76 := u4x2 h.g29.c4903 (neg2 b62) b36 b90
  have b68 : ¬ v 68 := u4x3 h.g18.c3464 (neg2 b89) b33 b34
  exact u4x4 h.g5.c682 (neg2 b76) b6 b5 b68

theorem d12080 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : v 7 := u5x0 (d12077 v h) (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b47 : v 47 := u6x0 (d12079 v h) (neg2 b84) (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c440 (neg2 b40) (neg2 b47) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b55 : v 55 := u4x2 h.g26.c4473 (neg2 b84) b49 b48
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b90 : v 90 := u5x4 h.g39.c7210 (neg2 b57) b5 b33 b83
  have b89 : ¬ v 89 := u5x4 h.g39.c7211 (neg2 b57) b5 b33 b83
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  exact u4x4 h.g5.c655 (neg2 b75) b5 b6 b68

theorem d12081 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x0 h.g3.c398 (neg2 b40) (neg2 b35) (neg2 b42)
  have b7 : v 7 := u5x0 (d12077 v h) (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b84 : ¬ v 84 := u5x0 (d12080 v h) (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b90 : ¬ v 90 := u6x0 (d12070 v h) b84 b33 (neg2 b40) (neg2 b41) b34
  have b47 : v 47 := u6x0 (d12073 v h) b84 (neg2 b40) (neg2 b35) (neg2 b42) b36
  have b48 : ¬ v 48 := u4x3 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41)
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b89 : ¬ v 89 := u6x2 (d9807 v h) (neg2 b42) (neg2 b35) (neg2 b40) (neg2 b41) b70
  have b71 : ¬ v 71 := u5x1 (d10605 v h) b6 b36 b5 b70
  have b85 : ¬ v 85 := u4x2 (d11663 v h) b6 b5 b70
  exact u9x9 (d10618 v h) b6 b90 b33 b89 b71 b85 b34 b36 b5

theorem d12082 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 50 ∨ v 71 ∨ v 70 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b57 : ¬ v 57 := u5x0 h.g39.c7216 b5 b33 b40 b90
  have b6 : v 6 := u4x0 (d11663 v h) b5 (neg2 b85) b70
  have b64 : v 64 := u4x3 h.g19.c3520 b36 b50 b57
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  exact u7x7 (d12031 v h) b5 b61 (neg2 b64) b40 b33 b7 b36

theorem d12083 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 68 ∨ v 70 ∨ v 48 ∨ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b71 : ¬ v 71 := u5x0 h.g20.c3646 b36 b40 b61 b68
  have b62 : ¬ v 62 := u4x0 h.g40.c7351 b40 b33 b90
  have b78 : ¬ v 78 := u4x1 (d11571 v h) b62 b7 b55
  have b85 : v 85 := u4x3 h.g45.c8056 b7 b71 b78
  have b91 : ¬ v 91 := u4x3 h.g45.c8057 b7 b71 b78
  have b49 : v 49 := u4x3 h.g45.c8058 b7 b71 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b82 : ¬ v 82 := u5x2 (d9269 v h) b33 b40 b91 b62
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  exact u4x4 h.g25.c4255 (neg2 b76) b48 b54 b68

theorem d12084 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3490 b34 b33 b70
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b71 : ¬ v 71 := u5x0 h.g20.c3646 b36 b40 b61 b68
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b5 : v 5 := u8x0 (d12082 v h) b50 b71 b70 b33 (neg2 b35) (neg2 b42) b36
  have b7 : v 7 := u9x0 (d12083 v h) b68 b70 b48 b33 b40 (neg2 b35) b34 b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b64 : ¬ v 64 := u5x0 h.g44.c7887 b6 b34 b84 b48
  have b43 : v 43 := u7x5 (d10966 v h) b55 b40 (neg2 b78) b6 b36 b49
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b4 : v 4 := u5x1 h.g36.c6724 (neg2 b57) b32 b83 b90
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  exact u5x5 h.g35.c6631 (neg2 b54) b32 b75 b39 b89

theorem d12085 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 29 ∨ v 55 ∨ v 71 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b64 : ¬ v 64 := u4x1 (d11675 v h) (neg2 b78) b55 b6
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b43 : v 43 := u7x5 (d10966 v h) b55 b40 (neg2 b78) b6 b36 b49
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b22 : v 22 := u5x1 h.g13.c2657 (neg2 b78) b55 b62 (neg2 b67)
  have b88 : ¬ v 88 := u4x3 h.g38.c7055 (neg2 b69) b39 b32
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  exact u4x4 h.g39.c7189 b26 b33 b40 b88

theorem d12086 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ v 61 ∨ ¬ v 85 ∨ ¬ v 29 ∨ v 68 ∨ v 71 ∨ ¬ v 7 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b74 : ¬ v 74 := u5x0 h.g20.c3727 b39 b40 b61 b68
  have b22 : v 22 := u4x0 h.g27.c4553 b74 b36 (neg2 b85)
  have b27 : ¬ v 27 := u4x2 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b48)
  have b28 : ¬ v 28 := u4x2 h.g2.c321 (neg2 b22) (neg2 b29) (neg2 b35)
  have b26 : ¬ v 26 := u4x2 h.g3.c361 (neg2 b22) (neg2 b43) (neg2 b47)
  have b91 : v 91 := u5x4 h.g45.c7966 (neg2 b67) b27 b34 b84
  exact u4x4 h.g15.c3033 (neg2 b91) b28 b26 b27

theorem d12087 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 55 ∨ v 68 ∨ v 71 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : ¬ v 78 := u12x0 (d12085 v h) (neg2 b29) b55 b71 (neg2 b7) b6 (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g42.c7588 b6 b34 b78
  have b90 : ¬ v 90 := u4x3 h.g42.c7589 b6 b34 b78
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b75 : ¬ v 75 := u4x0 h.g21.c3754 b40 b61 b68
  have b50 : ¬ v 50 := u4x1 (d11719 v h) b75 (neg2 b85) b36
  have b43 : ¬ v 43 := u13x0 (d12086 v h) b61 (neg2 b85) (neg2 b29) b68 b71 (neg2 b7) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b63 : ¬ v 63 := u4x2 h.g23.c4011 b43 b50 b49
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b57 : v 57 := u4x2 h.g22.c4008 b43 b50 b49
  have b56 : ¬ v 56 := u4x0 h.g28.c4743 b43 b75 b36
  have b69 : ¬ v 69 := u5x4 h.g21.c3818 (neg2 b85) b36 b56 b63
  have b54 : v 54 := u5x2 h.g25.c4277 (neg2 b77) b49 b61 (neg2 b70)
  have b5 : v 5 := u5x1 h.g39.c7216 (neg2 b57) b33 b40 b90
  have b64 : ¬ v 64 := u4x0 (d11560 v h) b56 (neg2 b85) b6
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7136 b33 b40 (neg2 b89)
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b13 : ¬ v 13 := u4x2 h.g2.c229 (neg2 b12) (neg2 b47) (neg2 b48)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b15 : v 15 := u4x0 h.g10.c1744 b50 b20 b64
  have b8 : v 8 := u4x0 h.g8.c1098 b50 b13 b14
  exact u4x4 h.g1.c130 (neg2 b8) (neg2 b15) (neg2 b12) (neg2 b19)

theorem d12088 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 68 ∨ v 71 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b29 : ¬ v 29 := u12x0 (d12087 v h) b55 b68 b71 (neg2 b7) b6 (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b64 : v 64 := u4x3 h.g15.c3058 b29 b33 b34
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  exact u4x4 (d11675 v h) (neg2 b78) (neg2 b64) b55 b6

theorem d12089 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 55 ∨ v 6 ∨ v 33 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  exact u5x5 h.g16.c3166 (neg2 b78) b29 b33 b34 b69

theorem d12090 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 71 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ v 40 ∨ ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b32 : ¬ v 32 := u6x0 (d10609 v h) (neg2 b7) (neg2 b35) b71 b85 (neg2 b42)
  have b5 : v 5 := u4x0 h.g38.c7108 b33 b40 b85
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d12091 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 71 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b85 : v 85 := u11x0 (d12090 v h) b71 (neg2 b7) (neg2 b48) (neg2 b47) b84 b33 b40 (neg2 b41) (neg2 b35) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u11x0 (d12088 v h) b68 b71 (neg2 b7) b6 (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b64 : ¬ v 64 := u5x0 h.g44.c7886 b6 b34 b84 (neg2 b90)
  have b83 : ¬ v 83 := u4x2 h.g42.c7574 b6 b71 (neg2 b90)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b54 : v 54 := u4x2 h.g5.c664 (neg2 b76) b6 b68
  have b82 : v 82 := u4x2 h.g43.c7805 (neg2 b54) b34 (neg2 b90)
  have b69 : v 69 := u4x3 h.g17.c3274 (neg2 b82) b33 b34
  have b63 : v 63 := u5x3 h.g21.c3836 (neg2 b85) b36 b40 (neg2 b69)
  have b77 : ¬ v 77 := u4x2 h.g49.c8526 (neg2 b63) b49 b83
  have b78 : v 78 := u4x2 h.g42.c7571 b6 b71 (neg2 b90)
  exact u5x5 h.g31.c5090 (neg2 b69) b36 b77 (neg2 b78) (neg2 b85)

theorem d12092 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b85 : v 85 := u11x0 (d12090 v h) b71 (neg2 b7) (neg2 b48) (neg2 b47) b84 b33 b40 (neg2 b41) (neg2 b35) (neg2 b42)
  have b68 : v 68 := u10x0 (d12091 v h) b71 (neg2 b7) b6 (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b82 : ¬ v 82 := u4x0 h.g17.c3275 b33 b34 (neg2 b68)
  have b32 : v 32 := u4x0 h.g16.c3140 b33 b34 (neg2 b68)
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b54 : ¬ v 54 := u4x0 h.g43.c7804 b34 b82 b89
  have b43 : ¬ v 43 := u7x5 (d11502 v h) (neg2 b32) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b7)
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  exact u4x4 h.g31.c5121 (neg2 b70) b43 b77 b36

theorem d12093 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 71 ∨ v 6 ∨ v 84 ∨ v 33 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b89 : ¬ v 89 := u4x3 h.g41.c7514 (neg2 b68) b33 b40
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  exact u5x5 h.g20.c3647 (neg2 b71) b36 b40 b61 (neg2 b69)

theorem d12094 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 29 ∨ v 89 ∨ ¬ v 54 ∨ ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 41 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  exact u4x4 h.g33.c6001 (neg2 b54) b31 b38 b89

theorem d12095 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 6 ∨ ¬ v 48 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b62 : ¬ v 62 := u6x0 (d10733 v h) b84 b40 (neg2 b71) b34 b36
  have b68 : ¬ v 68 := u8x0 (d12093 v h) (neg2 b71) b6 b84 b33 b40 b34 b36
  have b61 : v 61 := u5x3 h.g20.c3646 (neg2 b71) b36 b40 b68
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b29 : v 29 := u4x1 h.g28.c4705 (neg2 b54) b36 b89
  have b55 : ¬ v 55 := u4x0 h.g28.c4723 b36 (neg2 b71) b89
  have b45 : ¬ v 45 := u7x0 (d12094 v h) (neg2 b29) b89 (neg2 b54) (neg2 b43) (neg2 b48) (neg2 b41)
  have b80 : ¬ v 80 := u5x0 h.g25.c4359 b45 b55 b62 b49
  have b77 : v 77 := u4x2 h.g34.c6411 (neg2 b70) b45 b84
  have b21 : v 21 := u4x0 h.g46.c8121 (neg2 b77) b80 b49
  have b20 : v 20 := u4x0 h.g42.c7643 b34 b80 (neg2 b90)
  exact u4x4 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b21) (neg2 b42)

theorem d12096 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 7 ∨ v 71 ∨ v 6 ∨ v 49 ∨ ¬ v 48 ∨ v 84 ∨ v 33 ∨ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b43 : v 43 := u9x0 (d10251 v h) b50 b6 b36 b33 (neg2 b48) (neg2 b41) b7 (neg2 b70)
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b29 : v 29 := u7x0 (d12089 v h) (neg2 b55) b6 b33 b40 b34 b36
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b64 : ¬ v 64 := u5x0 h.g44.c7886 b6 b34 b84 (neg2 b90)
  have b83 : ¬ v 83 := u4x2 h.g42.c7574 b6 b71 (neg2 b90)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b76 : v 76 := u5x2 h.g48.c8355 (neg2 b57) b7 b83 b49
  have b77 : ¬ v 77 := u5x2 h.g48.c8364 (neg2 b57) b7 b83 b49
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  exact u7x7 (d12094 v h) (neg2 b45) (neg2 b29) b89 (neg2 b54) (neg2 b43) (neg2 b48) (neg2 b41)

theorem d12097 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 43 ∨ v 50 ∨ ¬ v 55 ∨ v 7 ∨ v 6 ∨ v 49 ∨ ¬ v 48 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b64 : v 64 := u4x3 h.g10.c1744 b15 b50 b20
  have b91 : ¬ v 91 := u4x0 h.g8.c1071 b7 b56 b6
  exact u5x5 h.g44.c7885 (neg2 b64) b6 b34 b84 b91

theorem d12098 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b71 : ¬ v 71 := u8x0 (d12095 v h) b6 (neg2 b48) b84 b33 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u9x1 (d12092 v h) b71 b6 (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b29 : v 29 := u7x0 (d12089 v h) (neg2 b55) b6 b33 b40 b34 b36
  have b43 : v 43 := u9x0 (d10251 v h) b50 b6 b36 b33 (neg2 b48) (neg2 b41) b7 (neg2 b70)
  have b61 : ¬ v 61 := u12x0 (d12096 v h) b7 b71 b6 b49 (neg2 b48) b84 b33 b40 (neg2 b41) b34 b36
  have b75 : v 75 := u14x0 (d12097 v h) (neg2 b43) b50 (neg2 b55) b7 b6 b49 (neg2 b48) (neg2 b47) b84 b33 b40 b34 b36
  have b68 : v 68 := u4x3 h.g21.c3754 (neg2 b75) b40 b61
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b32 : v 32 := u4x0 h.g16.c3140 b33 b34 (neg2 b68)
  have b56 : v 56 := u4x2 h.g8.c1071 (neg2 b91) b7 b6
  have b39 : ¬ v 39 := u4x1 h.g3.c396 (neg2 b32) (neg2 b35) (neg2 b42)
  have b46 : ¬ v 46 := u4x3 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b32)
  have b77 : ¬ v 77 := u5x0 h.g25.c4286 b49 (neg2 b56) b61 (neg2 b70)
  exact u4x4 h.g38.c7065 (neg2 b70) b46 b77 b39

theorem d12099 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 84 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u7x0 (d12084 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b6 : v 6 := u7x0 (d12098 v h) (neg2 b47) b84 b33 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u5x3 (d12058 v h) b33 b40 (neg2 b6) (neg2 b48)
  have b57 : ¬ v 57 := u4x0 (d11651 v h) b5 b7 (neg2 b85)
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b91 : v 91 := u5x4 h.g41.c7405 (neg2 b64) b5 b33 b40
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b83 : ¬ v 83 := u4x0 h.g17.c3301 b34 b33 b69
  exact u5x5 h.g49.c8525 (neg2 b63) b49 (neg2 b77) b83 (neg2 b91)

theorem d12100 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g42.c7569 b47 b33 b40
  have b62 : ¬ v 62 := u4x0 h.g40.c7353 b40 b33 b47
  have b69 : ¬ v 69 := u4x0 h.g41.c7542 b40 b33 b47
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b68 : ¬ v 68 := u4x0 h.g41.c7515 b33 b40 b47
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b89 : ¬ v 89 := u4x0 h.g18.c3463 b33 b34 b70
  have b75 : ¬ v 75 := u4x0 h.g24.c4240 b47 b61 b68
  have b7 : v 7 := u9x0 (d12083 v h) b68 b70 b48 b33 b40 (neg2 b35) b34 b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  exact u4x4 h.g42.c7590 b6 b34 b78 b48

theorem d12102 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 61 ∨ ¬ v 43 ∨ ¬ v 55 ∨ ¬ v 29 ∨ ¬ v 7 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b68 : v 68 := u4x3 h.g21.c3754 (neg2 b75) b40 b61
  exact u4x4 h.g16.c3140 b32 b33 b34 (neg2 b68)

theorem d12103 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 63 ∨ ¬ v 43 ∨ v 77 ∨ v 56 ∨ ¬ v 55 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b89 : v 89 := u10x0 (d12102 v h) b61 (neg2 b43) (neg2 b55) (neg2 b29) (neg2 b7) b33 (neg2 b35) (neg2 b42) b36
  have b68 : ¬ v 68 := u5x0 h.g41.c7496 b33 b77 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b71 : ¬ v 71 := u5x0 h.g20.c3646 b36 b40 b61 b68
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b22 : ¬ v 22 := u4x0 h.g3.c361 (neg2 b43) (neg2 b26) (neg2 b47)
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b91 : ¬ v 91 := u4x0 h.g12.c2361 b21 b56 b63
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  exact u5x5 h.g30.c5038 (neg2 b67) b22 b77 b36 b91

theorem d12104 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 7 ∨ v 48 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b50 : ¬ v 50 := u4x3 (d11666 v h) b69 (neg2 b78) b6
  have b5 : v 5 := u4x2 (d11665 v h) b69 (neg2 b78) b6
  have b29 : v 29 := u5x1 h.g16.c3166 (neg2 b78) b33 b34 b69
  have b55 : v 55 := u4x3 (d11575 v h) b69 (neg2 b78) b6
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b76 : ¬ v 76 := u4x0 h.g25.c4257 b48 b54 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4284 b49 b54 b48
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8520 b49 b76 (neg2 b84)
  have b61 : v 61 := u13x0 (d12103 v h) b63 (neg2 b43) b77 b56 (neg2 b55) (neg2 b29) (neg2 b5) (neg2 b7) b33 (neg2 b35) (neg2 b42) b36
  have b89 : ¬ v 89 := u4x3 h.g40.c7325 (neg2 b61) b33 b40
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b67 : v 67 := u4x3 h.g16.c3139 b32 b33 b34
  have b46 : v 46 := u4x3 h.g36.c6834 (neg2 b61) b32 b83
  have b27 : v 27 := u4x1 h.g15.c2987 (neg2 b90) b56 (neg2 b67)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b74 : ¬ v 74 := u5x0 h.g5.c610 b4 b54 b6 b68
  exact u4x4 h.g46.c8142 b28 b74 (neg2 b84) b49

theorem d12105 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 56 ∨ ¬ v 5 ∨ ¬ v 90 ∨ ¬ v 7 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b20 : ¬ v 20 := u4x2 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b27)
  exact u4x4 h.g12.c2340 (neg2 b90) b20 b56 b21

theorem d12106 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 68 ∨ ¬ v 75 ∨ v 62 ∨ ¬ v 84 ∨ ¬ v 41 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u4x2 h.g11.c1951 (neg2 b75) b19 b68
  have b21 : v 21 := u4x1 h.g11.c2190 (neg2 b84) b19 b62
  exact u4x4 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b21) (neg2 b42)

theorem d12107 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 7 ∨ v 48 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b69 : v 69 := u8x0 (d12104 v h) (neg2 b7) b48 b6 b33 (neg2 b35) (neg2 b42) b36
  have b89 : ¬ v 89 := u4x3 h.g41.c7541 (neg2 b69) b40 b33
  have b91 : v 91 := u4x3 h.g41.c7540 (neg2 b69) b40 b33
  have b62 : ¬ v 62 := u4x2 h.g19.c3542 b36 b40 (neg2 b69)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b29 : v 29 := u7x0 (d12089 v h) (neg2 b55) b6 b33 b40 b34 b36
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b61 : v 61 := u4x2 h.g21.c3755 (neg2 b75) b40 (neg2 b69)
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b5 : v 5 := u4x1 h.g5.c655 (neg2 b75) b6 b68
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b19 : v 19 := u7x0 (d12106 v h) b68 (neg2 b75) b62 (neg2 b84) (neg2 b41) (neg2 b42)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b77 : ¬ v 77 := u4x1 h.g46.c8124 b21 (neg2 b84) b49
  have b73 : v 73 := u4x1 h.g46.c8115 b21 (neg2 b84) b49
  have b63 : v 63 := u4x3 h.g12.c2361 (neg2 b91) b21 b56
  have b43 : v 43 := u5x4 h.g31.c5091 (neg2 b69) b36 b77 (neg2 b78)
  have b38 : v 38 := u4x1 h.g33.c6019 (neg2 b55) (neg2 b73) b89
  have b45 : v 45 := u4x1 h.g34.c6231 (neg2 b63) (neg2 b73) b83
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b46 : v 46 := u4x3 h.g36.c6834 (neg2 b61) b32 b83
  have b39 : v 39 := u4x1 h.g36.c6676 (neg2 b55) b32 b89
  exact u4x4 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39) (neg2 b46)

theorem d12108 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 48 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b69 : v 69 := u8x0 (d12104 v h) (neg2 b7) b48 b6 b33 (neg2 b35) (neg2 b42) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3542 b36 b40 (neg2 b69)
  have b55 : ¬ v 55 := u8x0 (d12107 v h) (neg2 b7) b48 b6 b33 (neg2 b35) (neg2 b42) b36
  have b49 : v 49 := u4x1 h.g26.c4467 (neg2 b84) b55 b62
  have b21 : v 21 := u4x1 h.g11.c2172 (neg2 b84) b55 b62
  have b64 : ¬ v 64 := u4x0 (d11569 v h) b62 (neg2 b78) b55
  have b20 : ¬ v 20 := u4x0 h.g2.c294 (neg2 b41) (neg2 b21) (neg2 b42)
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b29 : v 29 := u4x0 h.g15.c3058 b33 b34 b64
  have b15 : v 15 := u4x0 h.g10.c1762 b19 b20 b64
  exact u4x4 h.g2.c258 (neg2 b15) (neg2 b29) (neg2 b21) (neg2 b35)

theorem d12109 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 29 ∨ v 7 ∨ ¬ v 78 ∨ v 48 ∨ v 6 ∨ ¬ v 84 ∨ v 33 ∨ v 40 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b85 : v 85 := u4x3 h.g45.c8059 b7 b71 (neg2 b84)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  have b49 : v 49 := u4x3 h.g45.c8061 b7 b71 (neg2 b84)
  have b56 : v 56 := u4x1 (d11558 v h) (neg2 b85) b7 b6
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b43 : ¬ v 43 := u4x1 h.g3.c405 (neg2 b29) (neg2 b35) (neg2 b49)
  exact u5x5 h.g25.c4318 (neg2 b78) b43 (neg2 b56) b48 b69

theorem d12110 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b7 : ¬ v 7 := u7x0 (d12108 v h) b48 b6 b33 (neg2 b35) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b29 : v 29 := u7x0 (d12089 v h) (neg2 b55) b6 b33 b40 b34 b36
  have b71 : v 71 := u10x0 (d12109 v h) (neg2 b29) b7 (neg2 b78) b48 b6 (neg2 b84) b33 b40 (neg2 b35)
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b69 : ¬ v 69 := u4x0 h.g41.c7541 b40 b33 (neg2 b89)
  exact u4x4 h.g17.c3274 (neg2 b82) b33 b34 b69

theorem d12111 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 49 ∨ v 6 ∨ ¬ v 84 ∨ v 33 ∨ v 40 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b55 : v 55 := u4x2 h.g7.c882 (neg2 b84) b7 b6
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b68 : ¬ v 68 := u5x0 h.g41.c7496 b33 b77 b40 (neg2 b89)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d12112 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 84 ∨ ¬ v 47 ∨ v 33 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u4x0 h.g38.c7109 b33 b40 (neg2 b89)
  have b19 : v 19 := u4x0 h.g39.c7163 b33 b40 (neg2 b89)
  have b12 : v 12 := u4x0 h.g38.c7136 b33 b40 (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7190 b33 b40 (neg2 b89)
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  have b13 : ¬ v 13 := u4x2 h.g2.c229 (neg2 b12) (neg2 b47) (neg2 b48)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b52 : ¬ v 52 := u4x2 h.g11.c2187 (neg2 b84) b21 b20
  have b10 : v 10 := u4x0 h.g8.c1125 b52 b13 b14
  have b24 : v 24 := u4x0 h.g12.c2448 b52 b27 b28
  exact u4x4 h.g1.c160 (neg2 b10) (neg2 b24) (neg2 b12) (neg2 b26)

theorem d12113 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ ¬ v 55 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b48 : v 48 := u6x0 (d12110 v h) b6 b33 (neg2 b35) (neg2 b42) b36
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b7 : v 7 := u7x0 (d12111 v h) b49 b6 (neg2 b84) b33 b40 b36
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b71 : ¬ v 71 := u4x2 h.g28.c4723 (neg2 b55) b36 b89
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b29 : v 29 := u7x0 (d12089 v h) (neg2 b55) b6 b33 b40 b34 b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : ¬ v 77 := u4x1 h.g46.c8124 b21 (neg2 b84) b49
  have b73 : v 73 := u4x1 h.g46.c8115 b21 (neg2 b84) b49
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b38 : v 38 := u4x1 h.g33.c6019 (neg2 b55) (neg2 b73) b89
  have b32 : ¬ v 32 := u7x0 (d11502 v h) b71 (neg2 b29) (neg2 b35) (neg2 b42) (neg2 b43) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b68 : ¬ v 68 := u4x3 h.g16.c3140 b32 b33 b34
  have b50 : v 50 := u4x1 h.g10.c1746 b15 b20 b21
  exact u5x5 h.g5.c592 (neg2 b73) b3 (neg2 b50) b6 b68

theorem d12114 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 55 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12110 v h) b6 b33 (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b7 : v 7 := u7x0 (d12111 v h) b49 b6 (neg2 b84) b33 b40 b36
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b29 : v 29 := u7x0 (d12089 v h) (neg2 b55) b6 b33 b40 b34 b36
  have b20 : ¬ v 20 := u4x2 h.g2.c313 (neg2 b19) (neg2 b47) (neg2 b48)
  have b21 : v 21 := u8x0 (d12113 v h) (neg2 b19) (neg2 b55) b6 b33 (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c41 (neg2 b19) (neg2 b7) (neg2 b21)
  have b15 : ¬ v 15 := u4x0 h.g2.c258 (neg2 b29) (neg2 b21) (neg2 b35)
  have b85 : v 85 := u4x3 h.g38.c7108 b5 b33 b40
  have b64 : ¬ v 64 := u4x0 (d11672 v h) b6 b5 (neg2 b85)
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b50 : v 50 := u4x1 h.g10.c1744 b15 b20 b64
  have b82 : ¬ v 82 := u4x0 h.g17.c3275 b33 b34 (neg2 b68)
  exact u5x5 h.g43.c7696 (neg2 b50) b6 b34 b82 b89

theorem d12115 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 19 ∨ ¬ v 75 ∨ v 89 ∨ ¬ v 7 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u4x3 h.g11.c1951 (neg2 b75) b19 b20
  have b66 : ¬ v 66 := u4x3 h.g11.c1952 (neg2 b75) b19 b20
  have b82 : ¬ v 82 := u4x0 h.g17.c3275 b33 b34 (neg2 b68)
  have b31 : v 31 := u4x0 h.g16.c3113 b33 b34 (neg2 b68)
  have b52 : ¬ v 52 := u5x0 h.g43.c7750 b20 b34 b82 b89
  have b3 : ¬ v 3 := u4x0 h.g0.c78 (neg2 b31) (neg2 b7) (neg2 b35)
  exact u4x4 h.g4.c475 b3 b52 b6 b66

theorem d12116 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12110 v h) b6 b33 (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b7 : v 7 := u7x0 (d12111 v h) b49 b6 (neg2 b84) b33 b40 b36
  have b89 : ¬ v 89 := u7x0 (d12112 v h) (neg2 b7) (neg2 b48) (neg2 b84) (neg2 b47) b33 b40
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b19 : ¬ v 19 := u7x0 (d12114 v h) (neg2 b55) b6 b33 (neg2 b35) (neg2 b42) b36
  have b20 : v 20 := u9x0 (d12115 v h) b19 (neg2 b75) b89 (neg2 b7) b6 b33 (neg2 b35) b34
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b61 : v 61 := u4x2 h.g11.c1947 (neg2 b75) b19 b21
  have b62 : v 62 := u4x3 h.g11.c2190 (neg2 b84) b21 b19
  have b90 : v 90 := u4x3 h.g40.c7324 (neg2 b61) b33 b40
  have b68 : v 68 := u4x3 h.g21.c3757 (neg2 b75) b40 (neg2 b62)
  exact u4x4 h.g18.c3491 (neg2 b90) b34 b33 (neg2 b68)

theorem d12117 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12110 v h) b6 b33 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b55 : ¬ v 55 := u6x0 (d12116 v h) b6 b33 (neg2 b35) (neg2 b42) b36
  have b62 : v 62 := u4x3 h.g26.c4467 (neg2 b84) b49 b55
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b78 : ¬ v 78 := u4x1 (d11575 v h) b69 b6 b55
  exact u4x4 h.g42.c7589 b6 b34 b78 (neg2 b90)

theorem d12118 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u5x0 (d12117 v h) b33 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b90 : v 90 := u4x3 h.g40.c7351 (neg2 b62) b40 b33
  have b82 : ¬ v 82 := u4x0 h.g17.c3274 b33 b34 b69
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b54 : ¬ v 54 := u4x0 h.g43.c7805 b34 b82 (neg2 b90)
  have b71 : ¬ v 71 := u5x0 h.g20.c3649 b36 b40 (neg2 b62) b68
  have b85 : v 85 := u4x3 h.g45.c8059 b7 b71 (neg2 b84)
  have b48 : ¬ v 48 := u6x1 (d8993 v h) (neg2 b41) (neg2 b42) b71 (neg2 b6) (neg2 b84)
  have b76 : v 76 := u4x2 h.g29.c4904 (neg2 b62) b36 (neg2 b85)
  exact u4x4 h.g25.c4255 (neg2 b76) b48 b54 b68

theorem d12119 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 43 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c405 (neg2 b29) (neg2 b43) (neg2 b35)
  exact u4x4 h.g45.c8061 b7 b71 (neg2 b84) b49

theorem d12120 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 48 ∨ v 50 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u4x3 h.g18.c3490 (neg2 b90) b34 b33
  have b68 : ¬ v 68 := u4x3 h.g18.c3491 (neg2 b90) b34 b33
  have b43 : v 43 := u4x0 h.g23.c4013 b50 b48 (neg2 b70)
  have b85 : ¬ v 85 := u6x0 (d12119 v h) (neg2 b43) b7 (neg2 b84) (neg2 b35) b36
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b61 : ¬ v 61 := u4x0 h.g40.c7325 b33 b40 (neg2 b89)
  exact u5x5 h.g20.c3646 (neg2 b71) b36 b40 b61 b68

theorem d12121 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 61 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ v 33 ∨ v 40 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  have b77 : ¬ v 77 := u4x1 h.g45.c8068 b7 (neg2 b84) b85
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b68 : v 68 := u5x4 h.g20.c3646 (neg2 b71) b36 b40 b61
  exact u5x5 h.g41.c7496 (neg2 b68) b33 b77 b40 (neg2 b89)

theorem d12122 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 50 ∨ v 36 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b90 : ¬ v 90 := u11x0 (d12120 v h) b48 b50 (neg2 b55) b7 (neg2 b84) b33 b40 (neg2 b35) b34 b36
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b85 : v 85 := u8x0 (d12121 v h) b61 (neg2 b55) b7 (neg2 b84) b33 b40 b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b91 : ¬ v 91 := u4x3 h.g45.c8060 b7 b71 (neg2 b84)
  exact u6x6 (d9471 v h) b33 b91 b40 b90 (neg2 b75) (neg2 b55)

theorem d12123 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b47 : v 47 := u5x0 (d12100 v h) b33 (neg2 b35) (neg2 b42) b36
  have b84 : v 84 := u6x1 (d12099 v h) (neg2 b47) b33 (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u5x0 (d12117 v h) b33 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b62 : ¬ v 62 := u5x0 (d12118 v h) b33 (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b55 : v 55 := u4x2 h.g7.c876 (neg2 b84) b7 b62
  have b50 : ¬ v 50 := u4x2 h.g7.c885 (neg2 b84) b7 b62
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  exact u10x10 (d12122 v h) b48 b50 b36 (neg2 b55) b7 (neg2 b84) b33 b40 (neg2 b35) b34

theorem d12124 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 50 ∨ v 48 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b56 : ¬ v 56 := u4x2 h.g26.c4482 (neg2 b84) b49 b48
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b69 : ¬ v 69 := u4x0 h.g41.c7523 b40 b77 (neg2 b89)
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b62 : ¬ v 62 := u5x3 h.g20.c3649 (neg2 b71) b36 b40 b68
  have b57 : ¬ v 57 := u4x3 h.g8.c1068 (neg2 b91) b7 b56
  have b63 : v 63 := u5x3 h.g8.c1064 (neg2 b91) b7 b56 (neg2 b64)
  have b76 : v 76 := u4x2 h.g49.c8520 (neg2 b63) b49 (neg2 b84)
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b21 : ¬ v 21 := u4x2 h.g2.c272 (neg2 b19) (neg2 b33) (neg2 b35)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  exact u4x4 h.g10.c1740 b15 b50 b57 b21

theorem d12125 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 47 ∨ v 50 ∨ v 48 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ v 40 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u4x3 h.g28.c4725 (neg2 b55) b36 (neg2 b71)
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b77 : ¬ v 77 := u4x1 h.g45.c8068 b7 (neg2 b84) b85
  have b29 : ¬ v 29 := u4x0 h.g3.c405 (neg2 b43) (neg2 b35) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 h.g41.c7551 b47 b77 b40
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  exact u4x4 h.g40.c7362 (neg2 b63) b47 b76 b40

theorem d12126 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 50 ∨ v 36 ∨ v 48 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ v 40 ∨ ¬ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u11x0 (d12125 v h) b47 b50 b48 (neg2 b55) b7 (neg2 b84) b40 (neg2 b35) b34 b36
  have b85 : v 85 := u4x3 h.g45.c8059 b7 b71 (neg2 b84)
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  exact u6x6 (d11094 v h) b40 (neg2 b75) (neg2 b85) b36 b47 b70

theorem d12127 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 48 ∨ v 36 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b47 : ¬ v 47 := u11x0 (d12124 v h) b50 b48 (neg2 b55) b7 (neg2 b84) (neg2 b33) b40 (neg2 b35) b34 b36
  exact u10x10 (d12126 v h) b47 b50 b36 b48 (neg2 b55) b7 (neg2 b84) b40 (neg2 b35) b34

theorem d12128 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 50 ∨ v 48 ∨ ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b75 : ¬ v 75 := u4x2 h.g40.c7344 (neg2 b62) b40 b47
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b89 : v 89 := u5x4 h.g46.c8167 (neg2 b50) b7 b75 (neg2 b84)
  exact u5x5 h.g22.c3937 (neg2 b89) b40 (neg2 b55) (neg2 b62) b70

theorem d12129 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 55 ∨ v 36 ∨ v 34 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b50 : v 50 := u10x0 (d12127 v h) b48 b36 (neg2 b55) b7 (neg2 b84) (neg2 b33) b40 (neg2 b35) b34
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b47 : v 47 := u7x0 (d12128 v h) (neg2 b50) b48 (neg2 b55) b7 (neg2 b84) b40
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b75 : v 75 := u5x2 h.g46.c8169 (neg2 b50) b7 (neg2 b84) b49
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  exact u4x4 h.g40.c7343 (neg2 b62) b40 (neg2 b75) (neg2 b89)

theorem d12130 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 89 ∨ v 49 ∨ v 7 ∨ ¬ v 84 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b62 : v 62 := u4x3 h.g7.c885 (neg2 b84) b7 (neg2 b50)
  have b75 : v 75 := u5x2 h.g46.c8169 (neg2 b50) b7 (neg2 b84) b49
  exact u4x4 h.g40.c7343 (neg2 b62) b40 (neg2 b75) (neg2 b89)

theorem d12131 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u9x0 (d12129 v h) (neg2 b55) b36 b34 b7 (neg2 b84) (neg2 b33) b40 (neg2 b35)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b71 : v 71 := u4x1 h.g45.c8061 b7 (neg2 b84) b49
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b43 : v 43 := u4x3 h.g28.c4725 (neg2 b55) b36 (neg2 b71)
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b50 : ¬ v 50 := u6x0 (d12130 v h) (neg2 b89) b49 b7 (neg2 b84) b40
  have b64 : v 64 := u4x3 h.g15.c3040 b29 b50 b34
  have b68 : ¬ v 68 := u4x3 h.g15.c3041 b29 b50 b34
  have b5 : v 5 := u5x1 h.g40.c7388 (neg2 b64) b77 b40 (neg2 b89)
  have b62 : ¬ v 62 := u5x3 h.g20.c3649 (neg2 b71) b36 b40 b68
  have b61 : v 61 := u5x3 h.g20.c3637 (neg2 b71) b36 (neg2 b55) b68
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b56 : ¬ v 56 := u5x2 h.g26.c4475 (neg2 b84) b49 b62 (neg2 b70)
  have b90 : v 90 := u5x4 h.g29.c4885 (neg2 b61) b29 (neg2 b71) b36
  exact u4x4 h.g8.c1043 (neg2 b90) b6 b56 (neg2 b64)

theorem d12132 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 7 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b55 : ¬ v 55 := u6x0 (d12131 v h) b7 (neg2 b84) (neg2 b35) (neg2 b42) b36
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b6 : v 6 := u4x3 h.g7.c882 (neg2 b84) b7 b55
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b71 : v 71 := u6x3 (d8993 v h) (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b6) (neg2 b84)
  have b63 : ¬ v 63 := u5x3 h.g26.c4469 (neg2 b84) b49 b55 (neg2 b70)
  have b77 : ¬ v 77 := u4x1 h.g45.c8070 b7 (neg2 b84) b49
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b68 : v 68 := u5x4 h.g20.c3649 (neg2 b71) b36 b40 (neg2 b62)
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b47 : v 47 := u4x1 h.g41.c7551 (neg2 b70) b77 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b50 : v 50 := u4x1 h.g15.c3041 b29 b34 (neg2 b68)
  exact u4x4 h.g8.c1074 (neg2 b91) b7 (neg2 b50) b63

theorem d12133 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : ¬ v 55 := u6x0 (d12131 v h) b7 (neg2 b84) (neg2 b35) (neg2 b42) b36
  have b62 : v 62 := u4x3 h.g7.c876 (neg2 b84) b7 b55
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b48 : ¬ v 48 := u6x0 (d12132 v h) b7 (neg2 b84) (neg2 b35) (neg2 b42) b36
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b85 : ¬ v 85 := u5x0 h.g22.c3838 b36 b40 (neg2 b62) b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b71 : v 71 := u4x1 h.g45.c8059 b7 (neg2 b84) b85
  exact u4x4 h.g29.c4912 (neg2 b62) b36 (neg2 b71) b90

theorem d12134 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 55 ∨ v 5 ∨ v 6 ∨ ¬ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u4x1 h.g26.c4473 (neg2 b84) b55 b48
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  exact u7x7 (d11911 v h) b47 (neg2 b57) b40 b5 b48 b6 b36

theorem d12135 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 5 ∨ v 6 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b64 : v 64 := u4x3 h.g19.c3541 b36 b40 (neg2 b62)
  have b78 : ¬ v 78 := u4x1 (d11665 v h) b69 b5 b6
  have b85 : ¬ v 85 := u4x3 (d11672 v h) (neg2 b64) b6 b5
  exact u4x4 h.g42.c7588 b6 b34 b78 b85

theorem d12136 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b7 : v 7 := u5x0 (d12133 v h) (neg2 b84) (neg2 b35) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u6x0 (d12135 v h) b5 b6 b40 b34 b36
  have b48 : v 48 := u9x0 (d12134 v h) b55 b5 b6 (neg2 b84) (neg2 b33) b40 (neg2 b35) b36
  have b49 : v 49 := u4x1 h.g26.c4467 (neg2 b84) b55 b62
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d12137 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b47 : ¬ v 47 := u4x1 h.g3.c419 (neg2 b33) (neg2 b35) (neg2 b49)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b64 : ¬ v 64 := u5x2 (d11860 v h) b5 b6 b47 b40
  have b57 : ¬ v 57 := u7x1 (d11911 v h) b47 b40 b5 b48 b6 b36
  exact u4x4 h.g19.c3538 b36 b40 b57 b64

theorem d12138 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 57 ∨ v 56 ∨ v 5 ∨ v 6 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  exact u4x4 h.g18.c3473 (neg2 b90) b34 b56 (neg2 b68)

theorem d12140 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 56 ∨ ¬ v 55 ∨ v 5 ∨ v 6 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : ¬ v 71 := u7x0 (d12138 v h) (neg2 b57) b56 b5 b6 b34 b36
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b75 : v 75 := u4x2 h.g28.c4714 (neg2 b55) b36 b89
  have b68 : v 68 := u4x3 h.g5.c655 (neg2 b75) b5 b6
  have b90 : v 90 := u5x4 h.g39.c7207 (neg2 b57) b5 (neg2 b75) b40
  exact u4x4 h.g18.c3473 (neg2 b90) b34 b56 (neg2 b68)

theorem d12141 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 55 ∨ v 36 ∨ v 5 ∨ v 6 ∨ v 40 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b57 : ¬ v 57 := u8x0 (d12140 v h) b56 (neg2 b55) b5 b6 b40 b34 b36
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b89 : ¬ v 89 := u4x0 h.g8.c1034 b5 b6 (neg2 b64)
  have b75 : ¬ v 75 := u4x0 h.g5.c656 b5 b6 (neg2 b64)
  exact u4x4 h.g28.c4714 (neg2 b55) b36 b75 b89

theorem d12142 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b7 : v 7 := u5x0 (d12133 v h) (neg2 b84) (neg2 b35) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b5 : ¬ v 5 := u4x0 h.g0.c83 (neg2 b33) (neg2 b7) (neg2 b35)
  have b62 : ¬ v 62 := u6x0 (d12135 v h) b5 b6 b40 b34 b36
  have b55 : v 55 := u5x0 (d12136 v h) (neg2 b84) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u5x0 (d12137 v h) (neg2 b7) (neg2 b35) (neg2 b42) b36
  have b56 : ¬ v 56 := u4x2 h.g26.c4476 (neg2 b84) b49 b62
  exact u7x7 (d12141 v h) b56 (neg2 b55) b36 b5 b6 b40 b34

theorem d12143 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 5 ∨ v 6 ∨ v 40 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b85 : ¬ v 85 := u4x3 (d11672 v h) (neg2 b64) b6 b5
  have b71 : ¬ v 71 := u4x0 (d11735 v h) (neg2 b64) b5 b6
  exact u4x4 h.g38.c7090 b5 b71 b40 b85

theorem d12144 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 4 ∨ v 78 ∨ v 49 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 71 ∨ v 5 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b39 : ¬ v 39 := u4x1 h.g0.c102 (neg2 b4) (neg2 b7) (neg2 b42)
  have b32 : ¬ v 32 := u4x1 h.g0.c81 (neg2 b4) (neg2 b7) (neg2 b35)
  exact u9x9 (d9768 v h) b78 b49 b71 (neg2 b77) b39 b32 b6 (neg2 b70) b5

theorem d12145 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 5 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b62 : ¬ v 62 := u6x0 (d12135 v h) b5 b6 b40 b34 b36
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b55 : ¬ v 55 := u7x1 (d12141 v h) b56 b36 b5 b6 b40 b34
  have b71 : ¬ v 71 := u7x0 (d12138 v h) (neg2 b57) b56 b5 b6 b34 b36
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b70 : v 70 := u4x3 (d11663 v h) b6 b5 (neg2 b85)
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b83 : ¬ v 83 := u4x0 h.g17.c3284 b34 b55 (neg2 b68)
  have b7 : v 7 := u4x3 (d11563 v h) (neg2 b57) (neg2 b85) b56
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b78 : ¬ v 78 := u5x0 h.g25.c4305 b43 b55 b62 b49
  have b4 : ¬ v 4 := u11x1 (d12144 v h) (neg2 b7) b78 b49 (neg2 b77) (neg2 b70) b71 b5 b6 (neg2 b35) (neg2 b42)
  exact u8x8 (d10925 v h) b4 (neg2 b47) b78 b83 b90 b71 (neg2 b33) (neg2 b57)

theorem d12146 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 56 ∨ v 5 ∨ v 6 ∨ v 84 ∨ ¬ v 33 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b68 : v 68 := u4x3 h.g5.c682 (neg2 b76) b6 b5
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  exact u5x5 h.g39.c7207 (neg2 b57) b5 (neg2 b75) b40 b90

theorem d12147 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b64 : ¬ v 64 := u4x0 (d12143 v h) b5 b6 b40
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b56 : v 56 := u6x0 (d12145 v h) b5 b6 (neg2 b35) (neg2 b42) b36
  have b71 : v 71 := u9x0 (d12146 v h) (neg2 b56) b5 b6 b84 (neg2 b33) b40 b34 b36
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  exact u4x4 h.g45.c7994 (neg2 b68) b34 b84 (neg2 b90)

theorem d12148 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 43 ∨ ¬ v 54 ∨ v 62 ∨ v 6 ∨ v 84 ∨ ¬ v 33 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : ¬ v 64 := u5x0 h.g44.c7886 b6 b34 b84 (neg2 b90)
  have b70 : v 70 := u4x3 h.g18.c3481 (neg2 b90) b34 (neg2 b54)
  have b48 : v 48 := u5x1 h.g45.c8048 (neg2 b70) b34 b84 (neg2 b90)
  have b82 : v 82 := u4x2 h.g43.c7805 (neg2 b54) b34 (neg2 b90)
  have b29 : v 29 := u4x0 h.g15.c3049 (neg2 b54) b34 b64
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b47 : v 47 := u4x1 h.g26.c4431 (neg2 b82) b62 b49
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12149 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12147 v h) b6 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b62 : ¬ v 62 := u6x0 (d10733 v h) b84 b40 (neg2 b71) b34 b36
  have b54 : v 54 := u4x0 (d11660 v h) (neg2 b71) b7 b6
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b43 : v 43 := u3x2 (d10871 v h) (neg2 b71) (neg2 b78)
  have b90 : ¬ v 90 := u10x0 (d12148 v h) (neg2 b43) (neg2 b54) b62 b6 b84 (neg2 b33) (neg2 b41) b34 (neg2 b42)
  have b57 : ¬ v 57 := u4x0 (d11629 v h) (neg2 b71) b90 b36
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b48 : v 48 := u5x4 h.g44.c7887 (neg2 b64) b6 b34 b84
  have b91 : v 91 := u5x4 h.g44.c7885 (neg2 b64) b6 b34 b84
  have b29 : v 29 := u5x1 h.g16.c3151 (neg2 b78) (neg2 b54) b62 b69
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b82 : ¬ v 82 := u4x0 h.g26.c4431 b47 b62 b49
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  exact u5x5 h.g8.c1070 (neg2 b91) b7 b56 b6 (neg2 b64)

theorem d12150 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 64 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12147 v h) b6 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b71 : ¬ v 71 := u5x0 (d12149 v h) b6 (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b91 : v 91 := u5x4 h.g44.c7885 (neg2 b64) b6 b34 b84
  have b78 : v 78 := u4x2 h.g45.c8057 b7 b71 (neg2 b91)
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b48 : v 48 := u5x4 h.g44.c7887 (neg2 b64) b6 b34 b84
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b90 : ¬ v 90 := u5x4 h.g44.c7886 (neg2 b64) b6 b34 b84
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b85 : ¬ v 85 := u6x5 (d8913 v h) b47 b40 (neg2 b55) b84 b36
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  exact u4x4 h.g36.c6832 (neg2 b61) b32 b83 b90

theorem d12151 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u5x0 (d12149 v h) b6 (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12147 v h) b6 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b48 : v 48 := u5x4 h.g44.c7887 (neg2 b64) b6 b34 b84
  have b91 : v 91 := u5x4 h.g44.c7885 (neg2 b64) b6 b34 b84
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b50 : ¬ v 50 := u5x2 h.g8.c1079 (neg2 b91) b7 b6 (neg2 b64)
  have b43 : v 43 := u4x0 h.g22.c4007 b50 b57 (neg2 b70)
  have b47 : v 47 := u6x0 (d12150 v h) (neg2 b64) b6 (neg2 b35) (neg2 b42) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b85 : ¬ v 85 := u3x1 (d10810 v h) b29 b36
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : ¬ v 39 := u4x0 h.g4.c437 (neg2 b46) (neg2 b41) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d12152 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b57 : v 57 := u5x0 (d12151 v h) b6 (neg2 b35) (neg2 b42) b36
  have b71 : ¬ v 71 := u5x0 (d12149 v h) b6 (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12147 v h) b6 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u5x4 h.g44.c7887 (neg2 b64) b6 b34 b84
  have b91 : v 91 := u5x4 h.g44.c7885 (neg2 b64) b6 b34 b84
  have b90 : ¬ v 90 := u5x4 h.g44.c7886 (neg2 b64) b6 b34 b84
  have b47 : v 47 := u6x0 (d12150 v h) (neg2 b64) b6 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b78 : v 78 := u4x2 h.g45.c8057 b7 b71 (neg2 b91)
  have b56 : v 56 := u4x2 h.g8.c1071 (neg2 b91) b7 b6
  have b29 : v 29 := u4x3 (d11718 v h) (neg2 b57) (neg2 b78) b90
  have b43 : v 43 := u6x4 (d10874 v h) (neg2 b56) b90 (neg2 b78) b40 b49
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12153 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ v 62 ∨ v 64 ∨ ¬ v 57 ∨ v 71 ∨ v 7 ∨ v 6 ∨ ¬ v 33 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b48 : v 48 := u4x2 h.g23.c4014 b43 b50 b49
  have b56 : ¬ v 56 := u5x2 h.g25.c4314 (neg2 b78) b43 b62 b49
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b85 : ¬ v 85 := u4x0 (d11558 v h) b56 b7 b6
  have b90 : ¬ v 90 := u4x0 h.g8.c1044 b6 b56 b7
  have b83 : ¬ v 83 := u4x2 h.g42.c7582 b6 (neg2 b76) b85
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  exact u5x5 h.g48.c8362 (neg2 b57) b7 (neg2 b77) b83 b90

theorem d12155 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 47 ∨ v 62 ∨ ¬ v 57 ∨ v 7 ∨ v 6 ∨ v 84 ∨ v 40 ∨ ¬ v 41 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b54 : v 54 := u4x2 h.g5.c693 (neg2 b77) b7 b6
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8364 (neg2 b57) b7 (neg2 b77) b49
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  exact u4x4 h.g22.c3944 (neg2 b89) b40 b63 (neg2 b69)

theorem d12156 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12147 v h) b6 (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c83 (neg2 b5) (neg2 b33) (neg2 b35)
  have b71 : ¬ v 71 := u5x0 (d12149 v h) b6 (neg2 b35) (neg2 b42) b36
  have b57 : v 57 := u5x0 (d12151 v h) b6 (neg2 b35) (neg2 b42) b36
  have b64 : ¬ v 64 := u5x0 (d12152 v h) b6 (neg2 b35) (neg2 b42) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b47 : ¬ v 47 := u11x0 (d12153 v h) b62 b64 (neg2 b57) b71 b7 b6 (neg2 b33) (neg2 b35) b34 b36
  have b48 : ¬ v 48 := u11x0 (d12155 v h) b47 b62 (neg2 b57) b7 b6 b84 b40 (neg2 b41) b34 (neg2 b42)
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b55 : v 55 := u4x0 (d11587 v h) (neg2 b78) b6 b7
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  exact u4x4 h.g22.c3943 (neg2 b89) b40 b63 b70

theorem d12157 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 47 ∨ v 62 ∨ ¬ v 57 ∨ v 7 ∨ v 84 ∨ v 40 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b54 : ¬ v 54 := u5x2 h.g18.c3475 (neg2 b90) b34 b63 b70
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b82 : v 82 := u5x3 h.g44.c7841 (neg2 b56) b48 b75 (neg2 b90)
  have b77 : ¬ v 77 := u5x0 h.g5.c688 b7 b54 (neg2 b57) b68
  have b69 : v 69 := u4x3 h.g26.c4429 (neg2 b82) b47 b62
  exact u5x5 h.g41.c7521 (neg2 b69) b40 b77 (neg2 b82) b47

theorem d12158 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 62 ∨ ¬ v 57 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u9x0 (d12157 v h) b47 b62 (neg2 b57) b7 b84 b40 b34 b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u5x3 h.g48.c8364 (neg2 b57) b7 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  have b89 : v 89 := u4x3 h.g43.c7804 (neg2 b54) b34 b82
  have b69 : v 69 := u4x3 h.g17.c3292 (neg2 b83) b34 (neg2 b54)
  exact u4x4 h.g22.c3944 (neg2 b89) b40 b63 (neg2 b69)

theorem d12159 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 57 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b47 : v 47 := u6x0 (d12158 v h) b62 (neg2 b57) (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b29 : v 29 := u4x0 h.g15.c3040 b50 b34 b64
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  exact u4x4 h.g23.c4014 b43 b50 b48 b49

theorem d12160 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 64 ∨ ¬ v 57 ∨ v 71 ∨ v 7 ∨ ¬ v 6 ∨ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 35 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b55 : v 55 := u4x2 (d11581 v h) (neg2 b78) (neg2 b57) b7
  have b50 : ¬ v 50 := u4x0 (d11582 v h) (neg2 b57) b7 (neg2 b78)
  have b5 : v 5 := u4x2 (d11652 v h) (neg2 b57) (neg2 b78) b7
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b43 : v 43 := u4x0 h.g23.c4014 b50 b48 b49
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b89 : v 89 := u4x3 h.g28.c4732 (neg2 b55) b36 b29
  have b91 : v 91 := u4x1 (d11709 v h) (neg2 b64) b36 b29
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b56 : v 56 := u5x2 h.g8.c1066 (neg2 b91) b7 (neg2 b57) b70
  have b76 : ¬ v 76 := u5x0 h.g25.c4263 b48 (neg2 b56) (neg2 b63) b49
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  exact u4x4 h.g49.c8517 (neg2 b63) b49 b76 b83

theorem d12161 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 76 ∨ v 47 ∨ v 84 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  exact u4x4 h.g25.c4273 (neg2 b76) b48 b47 b68

theorem d12162 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b64 : v 64 := u6x0 (d12159 v h) (neg2 b57) b71 (neg2 b35) (neg2 b42) b36
  have b47 : ¬ v 47 := u12x0 (d12160 v h) (neg2 b64) (neg2 b57) b71 b7 (neg2 b6) b84 (neg2 b33) b40 (neg2 b35) b34 b36
  have b62 : v 62 := u6x1 (d12158 v h) b47 (neg2 b57) (neg2 b35) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b76 : v 76 := u4x2 h.g40.c7335 (neg2 b62) b40 b47
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b83 : v 83 := u5x3 h.g48.c8364 (neg2 b57) b7 (neg2 b77) b49
  have b54 : v 54 := u4x2 h.g5.c690 (neg2 b77) b7 (neg2 b57)
  exact u4x4 h.g17.c3292 (neg2 b83) b34 (neg2 b54) b69

theorem d12163 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ ¬ v 48 ∨ ¬ v 5 ∨ v 71 ∨ ¬ v 6 ∨ v 84 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  exact u4x4 h.g38.c7077 (neg2 b70) b46 b32 b84

theorem d12164 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 47 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u4x0 h.g38.c7092 b71 b40 b47
  have b57 : ¬ v 57 := u5x0 (d12162 v h) b71 (neg2 b35) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b85 : v 85 := u10x0 (d12163 v h) (neg2 b48) (neg2 b5) b71 (neg2 b6) b84 (neg2 b33) (neg2 b41) (neg2 b35) (neg2 b42)
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b56 : v 56 := u4x0 (d11549 v h) b63 (neg2 b85) b7
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  have b19 : ¬ v 19 := u7x0 (d11220 v h) (neg2 b33) b50 (neg2 b29) (neg2 b6) (neg2 b35) (neg2 b5)
  have b73 : v 73 := u4x1 h.g39.c7146 b19 b40 b47
  exact u12x12 (d12052 v h) (neg2 b56) (neg2 b73) b19 b75 (neg2 b6) (neg2 b77) b69 (neg2 b85) b7 (neg2 b48) (neg2 b35) b36

theorem d12165 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b57 : ¬ v 57 := u5x0 (d12162 v h) b71 (neg2 b35) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u6x0 (d12164 v h) b47 b71 (neg2 b35) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b85 : ¬ v 85 := u4x2 (d11549 v h) b56 b63 b7
  have b89 : ¬ v 89 := u5x0 h.g22.c3925 b40 b56 b63 b70
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  exact u4x4 (d11570 v h) b62 b55 b69 (neg2 b78)

theorem d12166 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 89 ∨ v 32 ∨ v 48 ∨ v 49 ∨ ¬ v 64 ∨ ¬ v 6 ∨ v 84 ∨ ¬ v 41 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b4 : v 4 := u5x1 h.g37.c6913 (neg2 b64) b32 b84 b91
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b39 : ¬ v 39 := u4x1 h.g0.c101 (neg2 b4) (neg2 b6) (neg2 b41)
  exact u4x4 h.g36.c6649 (neg2 b54) b32 b39 b89

theorem d12167 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 32 ∨ v 48 ∨ ¬ v 78 ∨ v 49 ∨ ¬ v 47 ∨ v 57 ∨ v 7 ∨ ¬ v 6 ∨ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b89 : ¬ v 89 := u4x0 h.g22.c3943 b40 b63 b70
  have b91 : v 91 := u10x0 (d12166 v h) b89 b32 b48 b49 (neg2 b64) (neg2 b6) b84 (neg2 b41) b36
  have b56 : v 56 := u5x2 h.g8.c1063 (neg2 b91) b7 b63 b70
  have b43 : v 43 := u4x0 h.g23.c4017 (neg2 b56) b57 b49
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b55 : ¬ v 55 := u4x0 h.g28.c4732 b36 b29 b89
  exact u5x5 h.g16.c3148 (neg2 b78) b29 b55 b34 b69

theorem d12168 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 63 ∨ v 68 ∨ v 48 ∨ v 49 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : ¬ v 76 := u5x0 h.g25.c4261 b48 (neg2 b56) (neg2 b63) b68
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  exact u4x4 h.g49.c8517 (neg2 b63) b49 b76 b83

theorem d12169 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 85 ∨ v 48 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b47 : v 47 := u5x0 (d12165 v h) b71 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b57 : ¬ v 57 := u5x0 (d12162 v h) b71 (neg2 b35) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b63 : v 63 := u15x0 (d12167 v h) b32 b48 (neg2 b78) b49 (neg2 b47) b57 b7 (neg2 b6) b84 (neg2 b33) b40 (neg2 b41) b34 b36
  have b56 : ¬ v 56 := u6x0 (d12168 v h) (neg2 b63) b68 b48 b49 b34
  have b88 : ¬ v 88 := u5x0 h.g18.c3418 b32 b56 b34 b70
  have b90 : ¬ v 90 := u4x0 h.g18.c3472 b34 b56 b70
  have b43 : v 43 := u4x1 h.g30.c4932 (neg2 b63) b76 b36
  have b83 : v 83 := u5x3 h.g49.c8515 (neg2 b63) b49 b76 b90
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7674 b34 (neg2 b83) b48
  have b22 : v 22 := u4x0 h.g27.c4570 b29 b36 b88
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b8 : ¬ v 8 := u4x0 h.g1.c152 (neg2 b22) (neg2 b13) (neg2 b27)
  exact u5x5 h.g9.c1380 (neg2 b78) b8 b12 b62 b14

theorem d12170 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 48 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b47 : v 47 := u5x0 (d12165 v h) b71 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b57 : ¬ v 57 := u5x0 (d12162 v h) b71 (neg2 b35) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  have b32 : ¬ v 32 := u7x0 (d10749 v h) (neg2 b35) (neg2 b33) b71 b85 (neg2 b42) (neg2 b5)
  have b63 : v 63 := u15x0 (d12167 v h) b32 b48 (neg2 b78) b49 (neg2 b47) b57 b7 (neg2 b6) b84 (neg2 b33) b40 (neg2 b41) b34 b36
  have b76 : v 76 := u7x0 (d12169 v h) b85 b48 b71 (neg2 b35) (neg2 b42) b36
  have b54 : v 54 := u4x2 h.g25.c4257 (neg2 b76) b48 b49
  have b83 : ¬ v 83 := u5x3 h.g43.c7800 (neg2 b54) b34 (neg2 b76) b48
  have b29 : v 29 := u5x1 h.g16.c3157 (neg2 b78) (neg2 b54) b34 b69
  have b77 : ¬ v 77 := u4x2 h.g49.c8526 (neg2 b63) b49 b83
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  exact u4x4 (d11590 v h) (neg2 b64) b36 b43 b77

theorem d12171 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b47 : v 47 := u5x0 (d12165 v h) b71 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b78 : v 78 := u4x2 h.g45.c8058 b7 b71 b49
  have b57 : ¬ v 57 := u5x0 (d12162 v h) b71 (neg2 b35) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b85 : v 85 := u6x0 (d12170 v h) b48 b71 (neg2 b35) (neg2 b42) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b62 : ¬ v 62 := u5x3 h.g22.c3838 (neg2 b85) b36 b40 b70
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  exact u4x4 h.g22.c4008 b43 b50 b57 b49

theorem d12172 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b57 : ¬ v 57 := u5x0 (d12162 v h) b71 (neg2 b35) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b47 : v 47 := u5x0 (d12165 v h) b71 (neg2 b35) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b48 : v 48 := u5x0 (d12171 v h) b71 (neg2 b35) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b63 : v 63 := u4x1 (d11550 v h) b5 b7 (neg2 b85)
  have b83 : v 83 := u4x3 h.g49.c8526 (neg2 b63) b49 (neg2 b77)
  have b54 : v 54 := u4x2 h.g25.c4281 (neg2 b77) b49 (neg2 b63)
  exact u4x4 h.g17.c3292 (neg2 b83) b34 (neg2 b54) b69

theorem d12173 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 47 ∨ v 85 ∨ v 7 ∨ ¬ v 6 ∨ v 84 ∨ ¬ v 33 ∨ v 40 ∨ ¬ v 41 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g1.c124 (neg2 b47) (neg2 b6) (neg2 b48)
  have b77 : ¬ v 77 := u7x1 (d12059 v h) b5 b40 b85 b7 b34 b36
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d12174 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 47 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b71 : v 71 := u4x0 (d12172 v h) (neg2 b35) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b48 : ¬ v 48 := u11x0 (d12173 v h) (neg2 b47) b85 b7 (neg2 b6) b84 (neg2 b33) b40 (neg2 b41) b34 b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b29 : v 29 := u8x6 (d10490 v h) (neg2 b35) b85 b70 (neg2 b42) b49 b36 b5
  have b43 : v 43 := u6x1 (d10631 v h) (neg2 b71) (neg2 b42) b36 b5 b70
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12175 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 48 ∨ ¬ v 71 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b64 : ¬ v 64 := u4x0 (d11696 v h) b36 b43 (neg2 b71)
  have b50 : ¬ v 50 := u4x0 (d11697 v h) b36 b43 (neg2 b71)
  exact u4x4 h.g23.c4012 b43 b50 b48 b64

theorem d12176 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : v 71 := u4x0 (d12172 v h) (neg2 b35) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b33 : v 33 := u4x0 (d12123 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g3.c419 (neg2 b33) (neg2 b47) (neg2 b35)
  have b48 : ¬ v 48 := u11x0 (d12173 v h) (neg2 b47) b85 b7 (neg2 b6) b84 (neg2 b33) b40 (neg2 b41) b34 b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b61 : v 61 := u5x3 h.g20.c3646 (neg2 b71) b36 b40 b68
  have b5 : v 5 := u5x0 (d12174 v h) (neg2 b47) (neg2 b35) (neg2 b42) b36
  have b43 : v 43 := u4x0 (d12175 v h) b48 (neg2 b71) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b90 : v 90 := u4x3 h.g29.c4894 (neg2 b61) b29 b36
  have b56 : v 56 := u4x2 h.g18.c3472 (neg2 b90) b34 b70
  have b54 : ¬ v 54 := u4x2 h.g18.c3481 (neg2 b90) b34 b70
  have b44 : v 44 := u4x0 h.g23.c4050 (neg2 b56) b48 b49
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b63 : ¬ v 63 := u6x1 (d12168 v h) (neg2 b56) b68 b48 b49 b34
  have b57 : ¬ v 57 := u4x0 (d11645 v h) (neg2 b71) b68 b54
  have b30 : ¬ v 30 := u4x0 h.g3.c408 (neg2 b44) (neg2 b33) (neg2 b47)
  have b2 : ¬ v 2 := u4x0 h.g1.c114 (neg2 b44) (neg2 b5) (neg2 b47)
  have b32 : ¬ v 32 := u4x0 h.g3.c415 (neg2 b46) (neg2 b33) (neg2 b47)
  have b78 : v 78 := u4x2 h.g31.c5158 b2 b30 b85
  exact u15x15 (d12167 v h) b63 b32 b48 (neg2 b78) b49 (neg2 b47) b57 b7 (neg2 b6) b84 (neg2 b33) b40 (neg2 b41) b34 b36

theorem d12177 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 82 ∨ ¬ v 91 ∨ v 47 ∨ v 7 ∨ v 84 ∨ v 40 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b63 : v 63 := u5x3 h.g8.c1063 (neg2 b91) b7 b56 b70
  exact u4x4 h.g40.c7362 (neg2 b63) b47 b76 b40

theorem d12178 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : v 41 := u4x0 (d12067 v h) (neg2 b35) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 (d12081 v h) (neg2 b35) (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 (d12142 v h) (neg2 b35) (neg2 b42) b36
  have b6 : v 6 := u4x0 (d12156 v h) (neg2 b35) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b71 : v 71 := u4x0 (d12172 v h) (neg2 b35) (neg2 b42) b36
  have b62 : ¬ v 62 := u6x0 (d10733 v h) b84 b40 (neg2 b71) b34 b36
  have b47 : ¬ v 47 := u4x0 (d12176 v h) (neg2 b35) (neg2 b42) b36
  have b57 : ¬ v 57 := u6x2 (d12158 v h) b47 b62 (neg2 b35) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4429 b47 b62 b69
  have b48 : v 48 := u8x0 (d12177 v h) b82 (neg2 b91) b47 b7 b84 b40 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b56 : ¬ v 56 := u4x0 h.g47.c8328 b49 b75 b82
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  exact u4x4 h.g8.c1065 (neg2 b91) b7 b56 b63

end Cached8101.SevenCore
