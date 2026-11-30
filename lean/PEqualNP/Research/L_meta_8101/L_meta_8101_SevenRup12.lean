import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenRup11

namespace Cached8101.SevenCore

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d12179 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 82 ∨ v 7 ∨ v 40 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b57 : ¬ v 57 := u4x0 (d11627 v h) (neg2 b71) b54 b7
  have b91 : ¬ v 91 := u4x0 h.g18.c3495 b35 b56 b63
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  exact u4x4 (d11700 v h) (neg2 b64) (neg2 b71) b36 b91

theorem d12180 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 40 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7560 (neg2 b70) b47 b40
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b62 : ¬ v 62 := u6x0 (d10733 v h) b84 b40 (neg2 b71) b34 b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b49 : v 49 := u9x0 (d12179 v h) b82 b7 b40 (neg2 b70) (neg2 b71) b47 b35 b36
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b45 : ¬ v 45 := u7x0 (d10624 v h) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b63 : ¬ v 63 := u4x2 h.g23.c4082 b45 b47 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g33.c6033 b45 b75 b82
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  exact u5x5 h.g18.c3494 (neg2 b91) b35 b56 b63 (neg2 b68)

theorem d12181 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 40 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : v 7 := u7x0 (d12180 v h) b40 (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b6 : v 6 := u7x5 (d11949 v h) (neg2 b71) b47 b41 b35 b40 b36
  have b68 : v 68 := u5x4 h.g20.c3652 (neg2 b71) b36 b40 b41
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  exact u4x4 h.g47.c8346 (neg2 b56) b49 b35 b82

theorem d12182 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b7 : v 7 := u7x0 (d12180 v h) b40 (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b41 : v 41 := u7x0 (d12181 v h) b40 (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  exact u4x4 h.g48.c8481 (neg2 b61) b35 b83 b49

theorem d12183 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b40 : v 40 := u6x0 (d12182 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : v 41 := u5x1 (d11520 v h) (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u4x1 (d11735 v h) (neg2 b71) b5 b6
  have b84 : v 84 := u9x1 (d10333 v h) b47 b34 b49 b6 b35 b36 b5 (neg2 b70)
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  exact u4x4 h.g19.c3532 b36 (neg2 b55) (neg2 b62) b64

theorem d12184 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : ¬ v 7 := u6x0 (d12183 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b40 : v 40 := u6x0 (d12182 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b6 : v 6 := u4x0 h.g42.c7591 b34 (neg2 b83) b85
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  exact u4x4 h.g8.c1029 (neg2 b89) b5 b63 b7

theorem d12185 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : ¬ v 41 := u6x0 (d12184 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : ¬ v 7 := u6x0 (d12183 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b90 : ¬ v 90 := u4x1 (d10184 v h) (neg2 b83) b34 b41
  have b68 : v 68 := u5x4 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  exact u4x4 h.g47.c8346 (neg2 b56) b49 b35 b82

theorem d12186 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u6x0 (d12185 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b41 : ¬ v 41 := u6x0 (d12184 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b7 : ¬ v 7 := u6x0 (d12183 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b68 : v 68 := u5x4 h.g20.c3643 (neg2 b71) b36 (neg2 b55) b41
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  exact u7x7 (d10624 v h) (neg2 b45) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)

theorem d12187 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b43 : v 43 := u4x1 h.g31.c5130 (neg2 b70) (neg2 b71) b36
  have b40 : v 40 := u6x0 (d12182 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b7 : ¬ v 7 := u6x0 (d12183 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b49 : v 49 := u6x0 (d12185 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b55 : ¬ v 55 := u6x0 (d12186 v h) (neg2 b48) (neg2 b71) b47 (neg2 b42) b36
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b45 : ¬ v 45 := u7x0 (d10624 v h) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)
  have b90 : v 90 := u4x3 h.g29.c4912 (neg2 b62) b36 (neg2 b71)
  have b56 : ¬ v 56 := u7x1 (d11463 v h) b45 b75 b84 (neg2 b33) (neg2 b40) (neg2 b70)
  exact u4x4 h.g18.c3474 (neg2 b90) b34 b56 b35

theorem d12188 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b48 : ¬ v 48 := u5x0 (d12187 v h) (neg2 b71) b47 (neg2 b42) b36
  have b43 : v 43 := u4x0 (d12175 v h) b48 (neg2 b71) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : v 84 := u4x3 h.g45.c8049 (neg2 b70) b48 b34
  have b49 : v 49 := u4x1 (d10375 v h) b47 b48 (neg2 b70)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b39 : v 39 := u10x1 (d12005 v h) (neg2 b70) b85 (neg2 b43) b48 (neg2 b7) b47 (neg2 b49) (neg2 b42) b36
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d12189 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u5x0 (d12188 v h) (neg2 b71) b47 (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d12187 v h) (neg2 b71) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b5 : v 5 := u4x1 h.g8.c1033 (neg2 b89) b6 b70
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  have b75 : v 75 := u11x0 (d11947 v h) b47 (neg2 b71) b35 (neg2 b57) b40 b48 b6 (neg2 b49) (neg2 b42) b36
  exact u4x4 h.g40.c7371 (neg2 b63) b47 (neg2 b75) b40

theorem d12190 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 68 ∨ ¬ v 7 ∨ v 48 ∨ ¬ v 71 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b61 : v 61 := u5x3 h.g20.c3637 (neg2 b71) b36 (neg2 b55) b68
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b90 : v 90 := u4x3 h.g48.c8479 (neg2 b61) b35 b83
  exact u4x4 h.g18.c3483 (neg2 b90) b34 (neg2 b54) b35

theorem d12191 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 55 ∨ v 68 ∨ v 70 ∨ ¬ v 71 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b91 : ¬ v 91 := u5x0 h.g19.c3508 b35 (neg2 b54) b34 b70
  exact u4x4 h.g31.c5101 (neg2 b69) b36 (neg2 b71) b91

theorem d12192 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : ¬ v 70 := u5x0 (d12188 v h) (neg2 b71) b47 (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d12187 v h) (neg2 b71) b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u7x0 (d12189 v h) (neg2 b7) (neg2 b49) (neg2 b71) b47 (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b55 : ¬ v 55 := u7x0 (d12190 v h) b68 (neg2 b7) b48 (neg2 b71) (neg2 b42) b36
  have b6 : v 6 := u7x0 (d12191 v h) b55 b68 b70 (neg2 b71) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b54 : ¬ v 54 := u5x0 h.g43.c7794 b34 b75 b41 b48
  exact u5x5 h.g20.c3634 (neg2 b71) b36 b54 b41 b68

theorem d12193 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 7 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d12187 v h) (neg2 b71) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b70 : ¬ v 70 := u5x0 (d12188 v h) (neg2 b71) b47 (neg2 b42) b36
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b6 : v 6 := u4x2 (d11587 v h) b55 (neg2 b78) b7
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b41 : v 41 := u6x2 (d10621 v h) (neg2 b71) (neg2 b62) b34 b36 b70
  have b40 : v 40 := u6x2 (d10733 v h) (neg2 b62) b84 (neg2 b71) b34 b36
  have b5 : v 5 := u7x5 (d10604 v h) b63 (neg2 b41) (neg2 b71) (neg2 b42) b36 b70
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12194 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 89 ∨ v 76 ∨ v 70 ∨ v 47 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b63 : v 63 := u4x2 h.g22.c3943 (neg2 b89) b40 b70
  exact u4x4 h.g40.c7362 (neg2 b63) b47 b76 b40

theorem d12195 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : ¬ v 70 := u5x0 (d12188 v h) (neg2 b71) b47 (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d12187 v h) (neg2 b71) b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8074 b7 b35 b85
  have b84 : ¬ v 84 := u4x2 h.g46.c8077 b7 b35 b85
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b55 : v 55 := u6x0 (d12193 v h) b7 (neg2 b71) b47 (neg2 b42) b36
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b89 : v 89 := u4x3 h.g28.c4723 (neg2 b55) b36 (neg2 b71)
  have b62 : ¬ v 62 := u5x3 h.g20.c3640 (neg2 b71) b36 (neg2 b55) b68
  have b5 : v 5 := u4x3 (d11584 v h) (neg2 b78) b62 b7
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b64 : ¬ v 64 := u5x0 h.g44.c7887 b6 b34 b84 b48
  exact u10x10 (d11956 v h) b68 b35 b64 b47 (neg2 b40) (neg2 b71) b48 b6 (neg2 b42) b36

theorem d12196 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u5x0 (d12187 v h) (neg2 b71) b47 (neg2 b42) b36
  have b7 : v 7 := u5x0 (d12195 v h) (neg2 b71) b47 (neg2 b42) b36
  have b49 : ¬ v 49 := u6x1 (d12192 v h) (neg2 b7) (neg2 b71) b47 (neg2 b42) b36
  have b84 : ¬ v 84 := u4x0 h.g26.c4491 b49 b47 b48
  have b76 : ¬ v 76 := u4x0 h.g25.c4275 b48 b47 b49
  have b82 : ¬ v 82 := u4x0 h.g26.c4437 b47 b48 b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b61 : ¬ v 61 := u5x0 h.g48.c8463 b35 b76 b83 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  exact u5x5 h.g20.c3628 (neg2 b71) b36 b54 b61 b68

theorem d12197 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 7 ∨ v 75 ∨ v 70 ∨ v 48 ∨ v 76 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b77 : ¬ v 77 := u4x0 h.g25.c4302 b49 b47 b48
  have b82 : ¬ v 82 := u4x0 h.g26.c4437 b47 b48 b49
  have b83 : ¬ v 83 := u4x0 h.g26.c4464 b48 b47 b49
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b5 : ¬ v 5 := u4x0 h.g0.c104 (neg2 b40) (neg2 b7) (neg2 b42)
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  exact u5x5 h.g8.c1018 (neg2 b89) b5 (neg2 b50) b63 b70

theorem d12198 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 62 ∨ v 57 ∨ v 56 ∨ v 63 ∨ v 75 ∨ v 70 ∨ v 71 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : ¬ v 85 := u4x2 (d11556 v h) b63 b56 b70
  have b78 : v 78 := u4x2 h.g38.c7084 b5 b71 b85
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  have b89 : ¬ v 89 := u5x0 h.g8.c1009 b5 b56 b63 b70
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  exact u4x4 (d11741 v h) b75 (neg2 b50) b89 b36

theorem d12199 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ v 63 ∨ v 83 ∨ ¬ v 7 ∨ v 75 ∨ v 48 ∨ v 76 ∨ v 84 ∨ v 71 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b61 : ¬ v 61 := u4x0 h.g48.c8479 b35 b83 b90
  have b5 : v 5 := u9x0 (d12198 v h) b62 b57 b56 b63 b75 b70 b71 b36
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b6 : v 6 := u5x1 h.g44.c7887 (neg2 b64) b34 b84 b48
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b21 : v 21 := u4x1 h.g11.c1983 (neg2 b77) b54 b61
  have b20 : v 20 := u4x0 h.g42.c7650 b34 b41 b48
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d12200 (v : Nat → Prop) (h : Inputs v) : v 83 ∨ ¬ v 7 ∨ v 48 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : ¬ v 83 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b49 : v 49 := u9x0 (d12197 v h) (neg2 b7) b75 b70 b48 b76 b47 (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b82 : v 82 := u11x0 (d12199 v h) b63 b83 (neg2 b7) b75 b48 b76 b84 b71 (neg2 b42) b36
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b5 : v 5 := u4x0 h.g38.c7089 b71 (neg2 b82) b47
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b85 : ¬ v 85 := u5x0 h.g21.c3836 b36 b40 b63 (neg2 b69)
  have b57 : v 57 := u4x2 h.g19.c3539 b36 b40 (neg2 b69)
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b4 : ¬ v 4 := u7x0 (d11053 v h) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b5)
  have b39 : v 39 := u4x2 h.g34.c6442 b4 b71 b85
  have b46 : v 46 := u5x4 h.g36.c6708 (neg2 b57) b4 b76 b83
  exact u4x4 h.g4.c438 (neg2 b39) (neg2 b46) (neg2 b42) (neg2 b49)

theorem d12201 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 48 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b83 : v 83 := u8x0 (d12200 v h) (neg2 b7) b48 b76 b84 b47 (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b41 : v 41 := u5x1 h.g44.c7818 (neg2 b55) b75 (neg2 b83) b48
  exact u4x4 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b7) (neg2 b42)

theorem d12202 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 48 ∨ v 76 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b56 : ¬ v 56 := u4x0 h.g44.c7863 b48 b34 (neg2 b83)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b57 : v 57 := u4x2 h.g19.c3530 b36 (neg2 b55) (neg2 b69)
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d12203 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 48 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b83 : ¬ v 83 := u6x0 (d12202 v h) b48 b76 b47 (neg2 b42) b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b7 : ¬ v 7 := u7x0 (d12201 v h) b48 b76 b84 b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b33 : v 33 := u4x1 h.g18.c3463 (neg2 b89) b34 b70
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  have b5 : v 5 := u4x1 h.g8.c1027 (neg2 b89) b63 b70
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b6 : ¬ v 6 := u4x2 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b41)
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b64 : ¬ v 64 := u5x0 h.g44.c7887 b6 b34 b84 b48
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  exact u7x7 (d11068 v h) (neg2 b26) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)

theorem d12204 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 55 ∨ v 7 ∨ v 48 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : ¬ v 78 := u4x1 (d11587 v h) b55 b6 b7
  exact u4x4 h.g42.c7590 b6 b34 b78 b48

theorem d12205 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 41 ∨ ¬ v 6 ∨ v 63 ∨ v 7 ∨ v 70 ∨ v 47 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b5 : v 5 := u6x2 (d11994 v h) b78 b7 b47 b35 b36
  have b40 : v 40 := u5x2 h.g21.c3835 (neg2 b85) b36 b63 b70
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12206 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 55 ∨ v 7 ∨ v 70 ∨ v 48 ∨ v 76 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b6 : v 6 := u5x0 (d12204 v h) b55 b7 b48 b34
  have b83 : ¬ v 83 := u6x0 (d12202 v h) b48 b76 b47 (neg2 b42) b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b78 : v 78 := u9x0 (d12205 v h) (neg2 b41) (neg2 b6) b63 b7 b70 b47 b35 b36
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b40 : v 40 := u4x1 h.g40.c7335 (neg2 b62) b76 b47
  have b85 : ¬ v 85 := u4x3 h.g29.c4904 (neg2 b62) b36 b76
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b5 : ¬ v 5 := u4x0 h.g0.c103 (neg2 b40) (neg2 b6) (neg2 b41)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  exact u4x4 h.g44.c7860 (neg2 b56) b48 b34 b82

theorem d12207 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b7 : ¬ v 7 := u7x0 (d12201 v h) b48 b76 b84 b47 (neg2 b42) b36
  have b55 : ¬ v 55 := u7x0 (d12203 v h) b48 b76 b84 b47 (neg2 b42) b36
  have b41 : ¬ v 41 := u9x0 (d12206 v h) b55 b7 b70 b48 b76 b47 (neg2 b42) b36
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8028 b41 b34 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3958 b41 b56 b70
  have b85 : ¬ v 85 := u5x0 h.g21.c3823 b36 b56 b41 b70
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  exact u4x4 (d11570 v h) b62 b55 b69 (neg2 b78)

theorem d12208 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 7 ∨ v 55 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b62 : v 62 := u4x0 (d11571 v h) (neg2 b78) b7 b55
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b40 : v 40 := u4x1 h.g40.c7335 (neg2 b62) b76 b47
  have b85 : ¬ v 85 := u4x3 h.g29.c4904 (neg2 b62) b36 b76
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b43 : v 43 := u4x3 h.g29.c4905 (neg2 b62) b36 b76
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b45 : v 45 := u7x0 (d11463 v h) (neg2 b56) b75 b84 (neg2 b33) (neg2 b40) (neg2 b70)
  have b49 : v 49 := u4x3 h.g48.c8481 (neg2 b61) b35 b83
  exact u7x7 (d10624 v h) (neg2 b45) (neg2 b49) b85 (neg2 b43) (neg2 b42) (neg2 b29) (neg2 b48)

theorem d12209 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 55 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b78 : ¬ v 78 := u8x0 (d12208 v h) b7 b55 b76 b84 b47 (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b49 : v 49 := u4x3 h.g46.c8076 b7 b35 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b57 : ¬ v 57 := u4x1 (d11636 v h) b76 (neg2 b85) b36
  have b50 : ¬ v 50 := u4x0 (d11551 v h) b63 b7 (neg2 b85)
  have b62 : ¬ v 62 := u5x0 h.g29.c4898 b36 b76 b83 (neg2 b85)
  have b56 : v 56 := u4x0 (d11549 v h) b63 (neg2 b85) b7
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b43 : v 43 := u4x0 h.g23.c4025 b47 b57 (neg2 b70)
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b6 : v 6 := u5x1 h.g44.c7891 (neg2 b64) b34 b41 b91
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  exact u5x5 h.g34.c6265 (neg2 b64) b3 b31 b84 b91

theorem d12210 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 55 ∨ v 75 ∨ ¬ v 33 ∨ ¬ v 48 ∨ v 76 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b57 : ¬ v 57 := u4x1 (d11636 v h) b76 (neg2 b85) b36
  have b43 : v 43 := u4x0 h.g23.c4025 b47 b57 (neg2 b70)
  have b64 : v 64 := u4x3 h.g19.c3538 b36 b40 b57
  have b56 : v 56 := u4x3 (d11561 v h) (neg2 b64) b63 (neg2 b85)
  have b49 : v 49 := u4x1 h.g47.c8346 (neg2 b56) b35 b82
  have b45 : v 45 := u4x1 h.g33.c6033 (neg2 b56) b75 b82
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b4 : ¬ v 4 := u7x0 (d11053 v h) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b5)
  have b31 : ¬ v 31 := u4x2 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b45)
  have b81 : ¬ v 81 := u5x0 h.g6.c800 b4 b55 b6 (neg2 b64)
  have b54 : ¬ v 54 := u4x1 h.g15.c3105 b31 b34 b35
  have b74 : v 74 := u7x0 (d9501 v h) b40 b47 (neg2 b33) (neg2 b29) b81 (neg2 b85)
  exact u5x5 h.g5.c611 (neg2 b74) b4 b54 b6 (neg2 b64)

theorem d12211 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ ¬ v 7 ∨ v 55 ∨ v 75 ∨ ¬ v 33 ∨ ¬ v 48 ∨ v 76 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b5 : v 5 := u4x0 h.g38.c7086 b71 b78 b47
  have b85 : ¬ v 85 := u11x0 (d12210 v h) (neg2 b5) (neg2 b7) b55 b75 (neg2 b33) (neg2 b48) b76 b47 (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7588 b34 b78 b85
  have b4 : v 4 := u4x0 h.g34.c6436 b71 b78 b85
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u6x6 (d12045 v h) (neg2 b4) b32 (neg2 b6) (neg2 b7) (neg2 b48) (neg2 b42)

theorem d12212 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 83 ∨ ¬ v 77 ∨ ¬ v 70 ∨ v 76 ∨ v 47 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  exact u5x5 h.g48.c8463 (neg2 b61) b35 b76 b83 b49

theorem d12213 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b7 : v 7 := u7x0 (d12209 v h) b55 b76 b84 b47 (neg2 b42) b36
  have b78 : v 78 := u10x0 (d12211 v h) (neg2 b7) b55 b75 (neg2 b33) (neg2 b48) b76 b47 (neg2 b42) b36
  have b49 : v 49 := u7x0 (d12212 v h) b83 (neg2 b77) (neg2 b70) b76 b47 b35
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b85 : v 85 := u4x3 h.g42.c7594 b6 b34 b41
  have b69 : v 69 := u4x0 (d11575 v h) (neg2 b78) b6 b55
  have b50 : ¬ v 50 := u4x1 (d11719 v h) b75 (neg2 b85) b36
  exact u4x4 h.g19.c3527 b36 b50 b41 (neg2 b69)

theorem d12214 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 85 ∨ ¬ v 77 ∨ ¬ v 48 ∨ v 76 ∨ v 71 ∨ v 47 ∨ v 35 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : v 41 := u4x2 h.g42.c7576 b6 b71 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  exact u7x7 (d12212 v h) b49 b83 (neg2 b77) (neg2 b70) b76 b47 b35

theorem d12215 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 48 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u6x6 (d12045 v h) (neg2 b4) b32 (neg2 b6) (neg2 b7) (neg2 b48) (neg2 b42)

theorem d12216 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b6 : v 6 := u10x0 (d12214 v h) b85 (neg2 b77) (neg2 b48) b76 b71 b47 b35 b34 (neg2 b42)
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b5 : v 5 := u4x1 h.g8.c1028 (neg2 b89) b63 (neg2 b64)
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b4 : ¬ v 4 := u7x0 (d12215 v h) (neg2 b5) (neg2 b7) (neg2 b6) (neg2 b33) (neg2 b48) (neg2 b42)
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b74 : ¬ v 74 := u5x2 h.g37.c6904 (neg2 b64) b4 b84 b91
  exact u6x6 (d9854 v h) b74 (neg2 b5) b81 b47 b49 (neg2 b7)

theorem d12217 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 49 ∨ ¬ v 64 ∨ v 63 ∨ v 4 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b43 : v 43 := u4x3 h.g28.c4716 (neg2 b55) b36 b75
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g47.c8346 b49 b35 b82
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b88 : ¬ v 88 := u5x0 h.g7.c983 b4 b56 b63 (neg2 b64)
  have b74 : ¬ v 74 := u5x2 h.g37.c6904 (neg2 b64) b4 b84 b91
  have b27 : v 27 := u4x0 h.g43.c7675 b34 b41 b88
  have b22 : v 22 := u4x0 h.g27.c4552 b74 b36 b88
  exact u4x4 h.g3.c362 (neg2 b22) (neg2 b43) (neg2 b27) (neg2 b48)

theorem d12218 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 64 ∨ v 63 ∨ v 4 ∨ ¬ v 5 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b7 : ¬ v 7 := u6x0 (d12216 v h) b76 b84 b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b6 : v 6 := u10x0 (d12214 v h) b85 (neg2 b77) (neg2 b48) b76 b71 b47 b35 b34 (neg2 b42)
  have b83 : v 83 := u7x1 (d12212 v h) b49 (neg2 b77) (neg2 b70) b76 b47 b35
  have b28 : v 28 := u4x0 h.g46.c8157 b35 b81 b49
  have b41 : v 41 := u10x0 (d12217 v h) b49 (neg2 b64) b63 b4 b76 b84 b47 (neg2 b42) b36
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b27 : ¬ v 27 := u4x0 h.g3.c357 (neg2 b41) (neg2 b28) (neg2 b42)
  have b62 : ¬ v 62 := u4x0 h.g40.c7335 b40 b76 b47
  have b88 : v 88 := u4x3 h.g43.c7672 b27 b34 (neg2 b83)
  have b82 : ¬ v 82 := u4x0 h.g26.c4430 b47 b62 (neg2 b70)
  have b56 : v 56 := u5x2 h.g7.c984 (neg2 b88) b4 b63 b7
  exact u5x5 h.g36.c6680 (neg2 b56) b46 b75 b82 (neg2 b88)

theorem d12219 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 39 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b7 : ¬ v 7 := u6x0 (d12216 v h) b76 b84 b47 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b90 : ¬ v 90 := u4x3 h.g44.c7820 (neg2 b55) b41 b75
  have b32 : v 32 := u4x2 h.g38.c7077 (neg2 b70) b46 b84
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b60 : v 60 := u4x2 h.g24.c4106 b46 b47 (neg2 b70)
  have b62 : ¬ v 62 := u4x0 h.g29.c4903 b36 b76 b90
  have b40 : ¬ v 40 := u4x3 h.g3.c394 (neg2 b32) (neg2 b39) (neg2 b33)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b22 : v 22 := u5x1 h.g29.c4849 (neg2 b60) b76 b36 b90
  have b50 : ¬ v 50 := u4x0 (d11586 v h) b62 (neg2 b78) b7
  have b29 : ¬ v 29 := u4x1 h.g2.c319 (neg2 b22) (neg2 b26) (neg2 b33)
  exact u4x4 h.g15.c3042 b29 b50 b34 b35

theorem d12220 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b7 : ¬ v 7 := u6x0 (d12216 v h) b76 b84 b47 (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b39 : v 39 := u4x2 h.g34.c6442 b4 b71 b85
  have b49 : ¬ v 49 := u7x0 (d12219 v h) (neg2 b39) b76 b84 b47 (neg2 b42) b36
  have b83 : v 83 := u7x1 (d12212 v h) b49 (neg2 b77) (neg2 b70) b76 b47 b35
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b63 : ¬ v 63 := u5x3 h.g25.c4298 (neg2 b77) b49 b47 (neg2 b70)
  have b64 : ¬ v 64 := u10x1 (d12218 v h) b49 b63 b4 (neg2 b5) b76 b84 b47 (neg2 b42) b36
  exact u4x4 h.g19.c3529 b36 (neg2 b55) b57 b64

theorem d12221 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b6 : v 6 := u10x0 (d12214 v h) b85 (neg2 b77) (neg2 b48) b76 b71 b47 b35 b34 (neg2 b42)
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b4 : v 4 := u7x0 (d12220 v h) (neg2 b5) b76 b84 b47 (neg2 b42) b36
  have b46 : ¬ v 46 := u4x1 h.g1.c122 (neg2 b4) (neg2 b6) (neg2 b48)
  have b32 : ¬ v 32 := u4x1 h.g0.c79 (neg2 b4) (neg2 b5) (neg2 b33)
  exact u4x4 h.g38.c7077 (neg2 b70) b46 b32 b84

theorem d12222 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : v 48 := u6x0 (d12207 v h) b76 b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b55 : v 55 := u6x0 (d12213 v h) b76 b84 b47 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b7 : ¬ v 7 := u6x0 (d12216 v h) b76 b84 b47 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  have b5 : ¬ v 5 := u6x0 (d12221 v h) b76 b84 b47 (neg2 b42) b36
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b63 : v 63 := u4x2 h.g8.c1029 (neg2 b89) b5 b7
  have b90 : v 90 := u4x3 h.g29.c4903 (neg2 b62) b36 b76
  have b49 : v 49 := u4x1 h.g25.c4299 (neg2 b77) b47 (neg2 b63)
  have b83 : v 83 := u5x3 h.g40.c7355 (neg2 b63) b47 b76 (neg2 b89)
  have b41 : v 41 := u4x3 (d10184 v h) (neg2 b83) (neg2 b90) b34
  exact u4x4 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42) (neg2 b49)

theorem d12223 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 5 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b40 : v 40 := u4x2 h.g38.c7092 b5 b71 b47
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b49 : v 49 := u4x1 h.g25.c4299 (neg2 b77) b47 (neg2 b63)
  have b43 : v 43 := u4x0 h.g23.c4028 b47 (neg2 b63) (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4082 b47 (neg2 b63) (neg2 b70)
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b7 : ¬ v 7 := u6x3 (d11487 v h) b47 (neg2 b43) b41 (neg2 b40) (neg2 b48)
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b90 : v 90 := u6x1 (d11490 v h) (neg2 b62) b38 (neg2 b45) b36 (neg2 b43)
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7994 b34 b84 (neg2 b90)
  exact u5x5 h.g21.c3766 (neg2 b76) b41 b54 (neg2 b62) b68

theorem d12224 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 41 ∨ v 63 ∨ ¬ v 78 ∨ v 5 ∨ ¬ v 76 ∨ v 84 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b89 : ¬ v 89 := u4x0 h.g8.c1029 b5 b63 b7
  have b91 : ¬ v 91 := u4x0 h.g8.c1083 b7 b5 b63
  have b54 : ¬ v 54 := u4x0 h.g43.c7810 b34 b41 b89
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  exact u5x5 h.g21.c3766 (neg2 b76) b41 b54 (neg2 b62) b68

theorem d12225 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 5 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b63 : ¬ v 63 := u6x0 (d12223 v h) b5 b84 b47 (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g38.c7086 b5 b71 b47
  have b40 : v 40 := u4x2 h.g38.c7092 b5 b71 b47
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b7 : v 7 := u8x0 (d12224 v h) b41 b63 (neg2 b78) b5 (neg2 b76) b84 b34
  have b43 : ¬ v 43 := u5x0 (d11520 v h) b41 (neg2 b7) (neg2 b40) (neg2 b48)
  have b6 : ¬ v 6 := u4x0 h.g1.c126 (neg2 b48) (neg2 b7) (neg2 b49)
  have b85 : v 85 := u9x0 (d10642 v h) b34 (neg2 b49) b71 b43 (neg2 b42) b36 b5 (neg2 b48)
  have b62 : v 62 := u6x1 (d10326 v h) b47 b71 b43 b5 (neg2 b70)
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b69 : v 69 := u4x0 (d11665 v h) (neg2 b78) b5 b6
  exact u5x5 h.g21.c3821 (neg2 b85) b36 b56 (neg2 b62) (neg2 b69)

theorem d12226 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b82 : ¬ v 82 := u4x2 h.g38.c7089 b5 b71 b47
  have b63 : ¬ v 63 := u6x0 (d12223 v h) b5 b84 b47 (neg2 b42) b36
  have b49 : ¬ v 49 := u6x0 (d12225 v h) b5 b84 b47 (neg2 b42) b36
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b6 : v 6 := u9x4 (d10333 v h) b47 b84 b34 b49 b35 b36 b5 (neg2 b70)
  have b54 : ¬ v 54 := u4x0 h.g47.c8292 b35 b82 b49
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b41 : v 41 := u8x5 (d10316 v h) (neg2 b76) (neg2 b83) b63 b54 b34 b36 b5
  have b89 : v 89 := u4x3 h.g28.c4714 (neg2 b55) b36 b75
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  exact u4x4 h.g8.c1029 (neg2 b89) b5 b63 b7

theorem d12227 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 81 ∨ ¬ v 26 ∨ v 74 ∨ ¬ v 33 ∨ ¬ v 70 ∨ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u4x2 h.g34.c6429 (neg2 b70) b45 b84
  have b24 : v 24 := u4x0 h.g33.c5844 b74 b81 b45
  exact u4x4 h.g2.c328 (neg2 b24) (neg2 b31) (neg2 b26) (neg2 b33)

theorem d12228 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 49 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b6 : v 6 := u4x0 h.g42.c7573 b71 (neg2 b83) b85
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b43 : v 43 := u7x3 (d10314 v h) b47 b49 b34 b35 b36 (neg2 b70)
  have b5 : v 5 := u5x0 (d12226 v h) b84 b47 (neg2 b42) b36
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b46 : ¬ v 46 := u6x0 (d10655 v h) (neg2 b6) b71 b85 (neg2 b41) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b32 : v 32 := u4x2 h.g38.c7077 (neg2 b70) b46 b84
  have b74 : ¬ v 74 := u4x2 h.g38.c7068 (neg2 b70) b46 b84
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b81 : ¬ v 81 := u4x2 h.g34.c6439 b4 b71 b85
  have b68 : v 68 := u5x0 (d9154 v h) (neg2 b26) (neg2 b76) (neg2 b5) b54
  have b91 : v 91 := u4x3 h.g45.c7993 (neg2 b68) b34 b84
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b45 : v 45 := u7x0 (d12227 v h) b81 (neg2 b26) b74 (neg2 b33) (neg2 b70) b84
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  exact u6x6 (d11490 v h) (neg2 b62) b90 b38 (neg2 b45) b36 (neg2 b43)

theorem d12229 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 21 ∨ v 80 ∨ ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : ¬ v 16 := u4x0 h.g2.c284 (neg2 b37) (neg2 b21) (neg2 b42)
  have b44 : ¬ v 44 := u4x1 h.g4.c427 (neg2 b37) (neg2 b38) (neg2 b45)
  have b30 : ¬ v 30 := u4x0 h.g3.c386 (neg2 b37) (neg2 b32) (neg2 b39)
  exact u4x4 h.g31.c5187 b16 b30 b80 b44

theorem d12230 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 55 ∨ v 75 ∨ ¬ v 48 ∨ v 71 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b44 : v 44 := u4x3 h.g32.c5364 (neg2 b55) b37 b75
  have b2 : v 2 := u4x0 h.g31.c5146 b71 b37 b85
  exact u4x4 h.g1.c115 (neg2 b2) (neg2 b44) (neg2 b6) (neg2 b48)

theorem d12231 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 21 ∨ v 80 ∨ ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 37 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 71 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b39 : ¬ v 39 := u8x2 (d12229 v h) (neg2 b37) (neg2 b32) (neg2 b21) b80 (neg2 b38) (neg2 b45) (neg2 b42)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d12232 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 37 ∨ ¬ v 62 ∨ v 90 ∨ ¬ v 6 ∨ v 85 ∨ ¬ v 43 ∨ v 49 ∨ ¬ v 5 ∨ ¬ v 77 ∨ ¬ v 33 ∨ ¬ v 48 ∨ v 84 ∨ v 71 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  have b38 : v 38 := u6x2 (d11490 v h) (neg2 b62) b90 (neg2 b45) b36 (neg2 b43)
  have b80 : ¬ v 80 := u4x2 h.g33.c5791 b3 b71 b85
  have b21 : v 21 := u4x0 h.g46.c8121 (neg2 b77) b80 b49
  have b32 : ¬ v 32 := u11x0 (d12231 v h) (neg2 b21) b80 (neg2 b38) (neg2 b45) (neg2 b37) b85 (neg2 b5) (neg2 b33) b71 (neg2 b42)
  have b46 : v 46 := u4x1 h.g38.c7077 (neg2 b70) b32 b84
  have b39 : v 39 := u4x1 h.g37.c6865 (neg2 b62) b32 b90
  exact u4x4 h.g4.c432 (neg2 b38) (neg2 b45) (neg2 b39) (neg2 b46)

theorem d12233 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d12226 v h) b84 b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b43 : v 43 := u7x3 (d10314 v h) b47 b49 b34 b35 b36 (neg2 b70)
  have b61 : v 61 := u5x3 h.g25.c4295 (neg2 b77) b49 b47 (neg2 b70)
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b6 : v 6 := u4x0 h.g42.c7573 b71 (neg2 b83) b85
  have b41 : ¬ v 41 := u6x0 (d12228 v h) b49 b84 b47 (neg2 b42) b36
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b90 : ¬ v 90 := u5x4 h.g44.c7826 (neg2 b55) b41 (neg2 b76) (neg2 b83)
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b62 : v 62 := u4x2 h.g26.c4431 (neg2 b82) b47 b49
  have b37 : v 37 := u7x0 (d12230 v h) (neg2 b6) b85 (neg2 b55) b75 (neg2 b48) b71
  have b45 : ¬ v 45 := u16x0 (d12232 v h) (neg2 b37) (neg2 b62) b90 (neg2 b6) b85 (neg2 b43) b49 (neg2 b5) (neg2 b77) (neg2 b33) (neg2 b48) b84 b71 (neg2 b42) b36
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b31 : v 31 := u4x2 h.g34.c6429 (neg2 b70) b45 b84
  have b80 : ¬ v 80 := u4x3 h.g33.c6036 (neg2 b56) b45 b75
  have b73 : ¬ v 73 := u4x2 h.g34.c6420 (neg2 b70) b45 b84
  have b38 : v 38 := u4x1 h.g33.c6012 (neg2 b55) b75 b45
  have b21 : v 21 := u4x1 h.g11.c1986 (neg2 b77) b54 (neg2 b59)
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b37) (neg2 b31) (neg2 b38)
  have b44 : v 44 := u4x1 h.g32.c5781 (neg2 b70) b30 b84
  have b39 : ¬ v 39 := u7x0 (d11811 v h) b73 (neg2 b37) (neg2 b44) b80 (neg2 b21) (neg2 b42)
  have b74 : ¬ v 74 := u4x2 h.g37.c6856 (neg2 b62) b39 b90
  have b40 : ¬ v 40 := u7x5 (d11463 v h) b45 (neg2 b56) b75 b84 (neg2 b33) (neg2 b70)
  have b26 : v 26 := u4x0 h.g39.c7173 b74 b40 b47
  have b69 : ¬ v 69 := u4x3 h.g21.c3788 (neg2 b76) b41 b40
  have b19 : v 19 := u4x1 h.g11.c2137 (neg2 b82) (neg2 b59) b69
  exact u7x7 (d11145 v h) (neg2 b26) (neg2 b19) (neg2 b21) (neg2 b77) b54 (neg2 b6) (neg2 b5)

theorem d12234 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 85 ∨ v 63 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : ¬ v 45 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u5x0 (d12233 v h) b84 b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b7 : ¬ v 7 := u4x2 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b49)
  have b5 : v 5 := u5x0 (d12226 v h) b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b77 : v 77 := u4x2 h.g41.c7545 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b31 : v 31 := u4x2 h.g34.c6429 (neg2 b70) b45 b84
  have b73 : ¬ v 73 := u4x2 h.g34.c6420 (neg2 b70) b45 b84
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b38 : v 38 := u4x2 h.g33.c5794 b3 b71 b85
  have b80 : ¬ v 80 := u4x2 h.g33.c5791 b3 b71 b85
  have b40 : ¬ v 40 := u4x3 h.g3.c391 (neg2 b31) (neg2 b38) (neg2 b33)
  have b19 : v 19 := u4x0 h.g38.c7140 b73 b80 b47
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b68 : v 68 := u4x3 h.g21.c3787 (neg2 b76) b41 b40
  have b90 : ¬ v 90 := u4x3 h.g45.c8000 (neg2 b68) b34 b41
  have b91 : v 91 := u4x3 h.g45.c7999 (neg2 b68) b34 b41
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b21 : v 21 := u4x0 h.g46.c8120 (neg2 b77) b80 (neg2 b91)
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b26 : ¬ v 26 := u7x0 (d11145 v h) (neg2 b19) (neg2 b21) (neg2 b77) b54 (neg2 b6) (neg2 b5)
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b27 : v 27 := u4x1 h.g14.c2815 (neg2 b83) b26 b69
  have b28 : v 28 := u4x1 h.g15.c3027 (neg2 b91) b26 b63
  exact u4x4 h.g3.c378 (neg2 b27) (neg2 b48) (neg2 b28) (neg2 b49)

theorem d12235 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 63 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b49 : v 49 := u5x0 (d12233 v h) b84 b47 (neg2 b42) b36
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b45 : v 45 := u7x0 (d12234 v h) b85 b63 b84 b47 (neg2 b42) b36
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c119 (neg2 b45) (neg2 b6) (neg2 b48)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d12236 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 43 ∨ ¬ v 85 ∨ v 41 ∨ v 75 ∨ ¬ v 48 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b52 : v 52 := u4x1 h.g15.c3096 b31 b34 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3105 b31 b34 b35
  have b15 : v 15 := u5x1 h.g28.c4634 (neg2 b52) b75 b36 (neg2 b85)
  have b68 : v 68 := u4x3 h.g21.c3769 (neg2 b76) b41 b54
  have b20 : ¬ v 20 := u4x2 h.g2.c299 (neg2 b15) (neg2 b43) (neg2 b48)
  have b87 : ¬ v 87 := u4x3 h.g34.c6374 (neg2 b68) b31 b84
  exact u4x4 h.g42.c7648 b20 b34 b41 b87

theorem d12237 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b49 : v 49 := u5x0 (d12233 v h) b84 b47 (neg2 b42) b36
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b5 : v 5 := u5x0 (d12226 v h) b84 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b33 : v 33 := u4x2 h.g42.c7563 (neg2 b70) b47 b84
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b85 : v 85 := u6x0 (d12235 v h) b63 b84 b47 (neg2 b42) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b50 : ¬ v 50 := u4x1 (d11719 v h) b75 (neg2 b85) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3527 b36 b50 b41
  have b64 : v 64 := u4x3 h.g19.c3526 b36 b50 b41
  have b56 : v 56 := u4x3 (d11561 v h) (neg2 b64) b63 (neg2 b85)
  have b43 : v 43 := u4x1 h.g28.c4743 (neg2 b56) b75 b36
  have b31 : v 31 := u10x0 (d12236 v h) (neg2 b43) (neg2 b85) b41 b75 (neg2 b48) (neg2 b76) b84 (neg2 b42) b36
  have b3 : ¬ v 3 := u4x0 h.g0.c76 (neg2 b31) (neg2 b5) (neg2 b33)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b78 : v 78 := u4x2 h.g33.c5790 b3 b71 b45
  have b59 : v 59 := u4x2 h.g23.c4079 b45 b47 (neg2 b70)
  have b82 : v 82 := u4x3 h.g33.c6033 (neg2 b56) b45 b75
  have b19 : v 19 := u5x1 h.g11.c2119 (neg2 b82) b55 (neg2 b59) b69
  have b15 : v 15 := u5x1 h.g11.c2011 (neg2 b78) b55 (neg2 b59) b69
  exact u4x4 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19) (neg2 b33)

theorem d12238 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 45 ∨ ¬ v 43 ∨ v 41 ∨ v 75 ∨ ¬ v 48 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b31 : v 31 := u10x0 (d12236 v h) (neg2 b43) (neg2 b85) b41 b75 (neg2 b48) (neg2 b76) b84 (neg2 b42) b36
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d12239 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b76 : v 76 := u5x0 (d12222 v h) b84 b47 (neg2 b42) b36
  have b48 : v 48 := u5x0 (d12161 v h) (neg2 b76) b47 b84 b34
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b75 : ¬ v 75 := u4x2 h.g42.c7554 (neg2 b70) b47 b84
  have b49 : v 49 := u5x0 (d12233 v h) b84 b47 (neg2 b42) b36
  have b41 : ¬ v 41 := u4x0 h.g4.c441 (neg2 b48) (neg2 b42) (neg2 b49)
  have b63 : v 63 := u5x0 (d12237 v h) b84 b47 (neg2 b42) b36
  have b43 : v 43 := u4x0 h.g23.c4028 b47 (neg2 b63) (neg2 b70)
  have b45 : v 45 := u4x0 h.g23.c4082 b47 (neg2 b63) (neg2 b70)
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b85 : ¬ v 85 := u10x0 (d12238 v h) (neg2 b45) (neg2 b43) b41 b75 (neg2 b48) (neg2 b76) b84 (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b3 : v 3 := u4x0 h.g33.c5794 b71 b38 b85
  exact u4x4 h.g1.c119 (neg2 b3) (neg2 b45) (neg2 b6) (neg2 b48)

theorem d12240 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 48 ∨ v 85 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b84 : v 84 := u4x0 (d12239 v h) b47 (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g45.c8059 b71 (neg2 b84) b85
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b90 : ¬ v 90 := u4x3 h.g44.c7838 (neg2 b55) b41 b34
  have b6 : v 6 := u4x0 h.g42.c7594 b34 b41 b85
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b49 : ¬ v 49 := u4x3 h.g1.c126 (neg2 b6) (neg2 b48) (neg2 b7)
  have b40 : ¬ v 40 := u10x8 (d11486 v h) (neg2 b84) b36 b35 (neg2 b42) (neg2 b6) b47 b49 (neg2 b7) (neg2 b70)
  have b77 : ¬ v 77 := u5x0 h.g25.c4295 b49 b47 b61 (neg2 b70)
  exact u4x4 h.g41.c7551 (neg2 b70) b47 b77 b40

theorem d12241 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 45 ∨ v 85 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b84 : v 84 := u4x0 (d12239 v h) b47 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : v 41 := u6x0 (d12240 v h) (neg2 b48) b85 b47 (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  have b43 : v 43 := u7x3 (d10314 v h) b47 b49 b34 b35 b36 (neg2 b70)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  exact u6x6 (d11490 v h) (neg2 b62) b90 b38 (neg2 b45) b36 (neg2 b43)

theorem d12242 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ v 85 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b84 : v 84 := u4x0 (d12239 v h) b47 (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g45.c8059 b71 (neg2 b84) b85
  have b48 : ¬ v 48 := u6x0 (d12241 v h) (neg2 b45) b85 b47 (neg2 b42) b36
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b38 : ¬ v 38 := u4x0 h.g4.c435 (neg2 b45) (neg2 b42) (neg2 b49)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  exact u4x4 h.g33.c5794 b3 b71 b38 b85

theorem d12243 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 83 ∨ v 6 ∨ v 45 ∨ v 54 ∨ ¬ v 55 ∨ ¬ v 33 ∨ v 71 ∨ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b31 : v 31 := u4x2 h.g33.c6030 (neg2 b55) b38 b45
  have b75 : v 75 := u4x2 h.g33.c6012 (neg2 b55) b38 b45
  have b3 : v 3 := u4x0 h.g33.c5796 b71 b38 b45
  have b5 : ¬ v 5 := u4x2 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b33)
  have b64 : ¬ v 64 := u5x4 h.g5.c638 (neg2 b75) b5 b54 b6
  have b57 : ¬ v 57 := u5x0 h.g39.c7203 b5 (neg2 b75) b83 b47
  exact u4x4 h.g19.c3529 b36 (neg2 b55) b57 b64

theorem d12244 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 85 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b45 : ¬ v 45 := u5x0 (d12242 v h) b85 b47 (neg2 b42) b36
  have b84 : v 84 := u4x0 (d12239 v h) b47 (neg2 b42) b36
  have b71 : ¬ v 71 := u4x0 (d12196 v h) b47 (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g45.c8059 b71 (neg2 b84) b85
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b49 : v 49 := u4x1 h.g26.c4491 (neg2 b84) b47 b48
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b70 : ¬ v 70 := u4x3 h.g23.c4085 b45 b47 b48
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b83 : ¬ v 83 := u4x2 h.g42.c7591 b6 b34 b85
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b38 : v 38 := u10x0 (d12243 v h) b83 b6 b45 b54 (neg2 b55) (neg2 b33) b71 b47 b36
  have b3 : ¬ v 3 := u4x0 h.g0.c99 (neg2 b38) (neg2 b7) (neg2 b42)
  have b80 : ¬ v 80 := u4x2 h.g33.c5791 b3 b71 b85
  have b20 : v 20 := u4x0 h.g42.c7644 b34 b80 b48
  have b21 : ¬ v 21 := u4x2 h.g2.c294 (neg2 b20) (neg2 b41) (neg2 b42)
  have b87 : v 87 := u4x3 h.g46.c8131 b21 b35 (neg2 b84)
  have b5 : v 5 := u5x2 h.g7.c979 (neg2 b87) b3 b6 b70
  have b56 : v 56 := u5x2 h.g7.c961 (neg2 b87) b3 b6 b70
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b4 : ¬ v 4 := u7x0 (d11053 v h) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b49) (neg2 b5)
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b39 : v 39 := u4x2 h.g34.c6442 b4 b71 b85
  have b75 : ¬ v 75 := u4x2 h.g41.c7533 (neg2 b69) b40 b47
  have b46 : ¬ v 46 := u4x1 h.g4.c438 (neg2 b39) (neg2 b42) (neg2 b49)
  have b18 : ¬ v 18 := u4x0 h.g2.c290 (neg2 b39) (neg2 b20) (neg2 b41)
  have b73 : ¬ v 73 := u12x1 (d11936 v h) (neg2 b55) (neg2 b7) b70 b75 (neg2 b78) b83 b71 b40 (neg2 b49) (neg2 b42) b36
  exact u4x4 h.g35.c6492 b18 b73 b80 b46

theorem d12245 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : v 84 := u4x0 (d12239 v h) b47 (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b48 : v 48 := u5x0 (d12244 v h) b85 b47 (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : v 41 := u6x0 (d12240 v h) (neg2 b48) b85 b47 (neg2 b42) b36
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  have b62 : v 62 := u4x3 h.g26.c4485 (neg2 b84) b49 b47
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  exact u4x4 h.g19.c3532 b36 (neg2 b55) (neg2 b62) b64

theorem d12246 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 41 ∨ ¬ v 75 ∨ ¬ v 84 ∨ v 47 ∨ v 35 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b49 : ¬ v 49 := u4x3 h.g4.c441 (neg2 b41) (neg2 b48) (neg2 b42)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  exact u4x4 h.g48.c8484 (neg2 b61) b35 (neg2 b84) b49

theorem d12247 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ ¬ v 85 ∨ ¬ v 55 ∨ v 47 ∨ v 34 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b83 : ¬ v 83 := u4x2 h.g45.c7998 (neg2 b68) b34 b48
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  exact u4x4 h.g40.c7365 (neg2 b63) b47 (neg2 b75) b83

theorem d12248 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : v 84 := u4x0 (d12239 v h) b47 (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b85 : v 85 := u4x0 (d12245 v h) b47 (neg2 b42) b36
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b48 : v 48 := u6x0 (d12247 v h) (neg2 b85) (neg2 b55) b47 b34 b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b41 : ¬ v 41 := u7x1 (d12246 v h) (neg2 b48) (neg2 b75) (neg2 b84) b47 b35 (neg2 b42)
  have b61 : v 61 := u4x2 h.g24.c4241 (neg2 b75) b47 (neg2 b70)
  have b90 : ¬ v 90 := u4x3 h.g44.c7838 (neg2 b55) b41 b34
  exact u4x4 h.g48.c8482 (neg2 b61) b35 (neg2 b84) b90

theorem d12249 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ ¬ v 85 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b64 : v 64 := u4x3 h.g19.c3535 b36 (neg2 b55) b41
  have b90 : ¬ v 90 := u4x3 h.g44.c7838 (neg2 b55) b41 b34
  have b70 : v 70 := u5x4 h.g21.c3832 (neg2 b85) b36 (neg2 b55) b41
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8482 b35 (neg2 b84) b90
  have b49 : v 49 := u5x1 (d10313 v h) (neg2 b84) (neg2 b77) b35 (neg2 b70)
  have b5 : v 5 := u4x1 h.g5.c650 (neg2 b75) b61 (neg2 b64)
  have b7 : v 7 := u4x1 h.g5.c687 (neg2 b77) b54 b61
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d12250 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 85 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u5x0 (d12249 v h) (neg2 b85) (neg2 b84) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b49 : v 49 := u5x1 (d10313 v h) (neg2 b84) (neg2 b77) b35 (neg2 b70)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b50 : v 50 := u4x1 h.g23.c4013 b43 b48 (neg2 b70)
  have b83 : ¬ v 83 := u4x3 h.g45.c8052 (neg2 b70) b48 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4256 b48 b54 (neg2 b70)
  have b63 : ¬ v 63 := u5x0 h.g30.c4925 b43 b76 b83 (neg2 b85)
  have b57 : ¬ v 57 := u4x1 (d11636 v h) b76 (neg2 b85) b36
  have b64 : ¬ v 64 := u4x0 (d11555 v h) b63 (neg2 b85) (neg2 b50)
  exact u4x4 h.g19.c3529 b36 (neg2 b55) b57 b64

theorem d12251 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ v 70 ∨ v 43 ∨ ¬ v 85 ∨ ¬ v 55 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b56 : ¬ v 56 := u4x1 h.g23.c4021 b43 b48 b64
  exact u4x4 (d11564 v h) (neg2 b57) b56 (neg2 b85) b70

theorem d12252 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b41 : v 41 := u5x0 (d12249 v h) (neg2 b85) (neg2 b84) (neg2 b42) b36
  have b70 : ¬ v 70 := u5x0 (d12250 v h) (neg2 b85) (neg2 b84) (neg2 b42) b36
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b63 : v 63 := u5x3 h.g21.c3826 (neg2 b85) b36 (neg2 b55) b70
  have b62 : ¬ v 62 := u5x3 h.g21.c3829 (neg2 b85) b36 (neg2 b55) b70
  have b49 : v 49 := u4x1 h.g49.c8538 (neg2 b63) b35 (neg2 b84)
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b64 : v 64 := u6x0 (d12251 v h) b70 b43 (neg2 b85) (neg2 b55) b36
  have b77 : v 77 := u4x3 (d11588 v h) (neg2 b85) (neg2 b64) b36
  have b6 : v 6 := u4x1 h.g5.c665 (neg2 b76) b54 (neg2 b64)
  have b7 : ¬ v 7 := u4x2 h.g0.c105 (neg2 b6) (neg2 b41) (neg2 b42)
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b5 : v 5 := u4x2 h.g7.c894 (neg2 b84) b7 b62
  have b90 : v 90 := u4x3 h.g48.c8482 (neg2 b61) b35 (neg2 b84)
  have b69 : ¬ v 69 := u4x3 h.g19.c3530 b36 (neg2 b55) b57
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b19 : v 19 := u4x1 h.g11.c2134 (neg2 b82) b62 b69
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  exact u4x4 h.g11.c1962 (neg2 b76) b20 b54 b21

theorem d12253 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 70 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u4x0 (d12252 v h) (neg2 b84) (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b78 : v 78 := u4x2 h.g42.c7590 b6 b34 b48
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b50 : ¬ v 50 := u4x3 (d11676 v h) (neg2 b78) (neg2 b64) b6
  have b5 : v 5 := u4x2 (d11677 v h) (neg2 b78) (neg2 b64) b6
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b49 : ¬ v 49 := u4x3 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7)
  have b43 : v 43 := u10x6 (d10968 v h) (neg2 b42) b6 b34 b85 (neg2 b7) b36 b49 (neg2 b5) b70
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12254 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u4x0 (d12252 v h) (neg2 b84) (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u2x1 (d11304 v h) b70
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b64 : ¬ v 64 := u5x0 (d12253 v h) b70 (neg2 b84) (neg2 b42) b36
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b49 : v 49 := u8x6 (d11877 v h) (neg2 b84) (neg2 b57) b70 b35 b6 b48 b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  exact u10x10 (d11914 v h) b64 b35 b40 b5 b48 (neg2 b33) b6 (neg2 b49) (neg2 b42) b36

theorem d12255 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 64 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u4x0 (d12252 v h) (neg2 b84) (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  exact u10x10 (d11914 v h) b64 b35 b40 b5 b48 (neg2 b33) b6 (neg2 b49) (neg2 b42) b36

theorem d12256 (v : Nat → Prop) (h : Inputs v) : v 64 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : ¬ v 64 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b70 : v 70 := u4x0 (d12254 v h) (neg2 b84) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : v 55 := u4x2 h.g17.c3312 (neg2 b84) b35 b34
  have b33 : v 33 := u4x2 h.g17.c3330 (neg2 b84) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b57 : v 57 := u4x2 h.g19.c3529 b36 (neg2 b55) b64
  have b49 : ¬ v 49 := u5x0 (d12255 v h) b64 (neg2 b84) (neg2 b42) b36
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b43 : v 43 := u4x1 h.g31.c5121 (neg2 b70) b77 b36
  have b29 : v 29 := u4x2 (d11625 v h) (neg2 b57) b90 b36
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12257 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b64 : v 64 := u4x0 (d12256 v h) (neg2 b84) (neg2 b42) b36
  have b70 : v 70 := u4x0 (d12254 v h) (neg2 b84) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b56 : ¬ v 56 := u4x0 h.g48.c8349 b49 b35 (neg2 b84)
  have b77 : ¬ v 77 := u5x2 (d10313 v h) (neg2 b84) b49 b35 (neg2 b70)
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  exact u4x4 (d11595 v h) b91 (neg2 b64) b77 b36

theorem d12258 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b85 : ¬ v 85 := u4x0 (d12252 v h) (neg2 b84) (neg2 b42) b36
  have b7 : v 7 := u4x0 h.g46.c8077 b35 (neg2 b84) b85
  have b64 : v 64 := u4x0 (d12256 v h) (neg2 b84) (neg2 b42) b36
  have b49 : v 49 := u4x0 (d12257 v h) (neg2 b84) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b71 : v 71 := u4x1 h.g38.c7090 b5 b40 b85
  have b91 : v 91 := u4x3 (d11700 v h) (neg2 b64) (neg2 b71) b36
  have b61 : v 61 := u4x3 (d11610 v h) (neg2 b71) (neg2 b64) b54
  exact u4x4 h.g48.c8483 (neg2 b61) b35 (neg2 b84) (neg2 b91)

theorem d12259 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 56 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 47 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u4x2 (d12143 v h) (neg2 b64) b5 b40
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  exact u4x4 h.g44.c7866 (neg2 b56) b48 b34 b41

theorem d12260 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 7 ∨ ¬ v 91 ∨ v 40 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b62 : v 62 := u4x1 (d11584 v h) (neg2 b78) b7 b5
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b71 : ¬ v 71 := u6x3 (d10733 v h) (neg2 b62) b84 b40 b34 b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b43 : v 43 := u5x1 h.g25.c4315 (neg2 b78) (neg2 b56) (neg2 b63) b69
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12262 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 7 ∨ ¬ v 91 ∨ v 40 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u6x0 (d12260 v h) b7 (neg2 b91) b40 (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b77 : v 77 := u4x1 (d11592 v h) (neg2 b64) b43 (neg2 b78)
  have b6 : v 6 := u4x3 h.g5.c693 (neg2 b77) b7 b54
  have b61 : v 61 := u4x3 h.g5.c687 (neg2 b77) b7 b54
  have b57 : ¬ v 57 := u4x3 h.g5.c690 (neg2 b77) b7 b54
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b69 : v 69 := u7x3 (d12027 v h) (neg2 b91) b43 (neg2 b61) b7 b48 b35
  exact u4x4 h.g19.c3539 b36 b40 b57 (neg2 b69)

theorem d12263 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b7 : ¬ v 7 := u7x0 (d12259 v h) (neg2 b56) (neg2 b49) (neg2 b64) (neg2 b47) b34 (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8075 b7 b35 (neg2 b91)
  have b5 : v 5 := u6x0 (d12260 v h) b7 (neg2 b91) b40 (neg2 b42) b36
  have b43 : v 43 := u7x0 (d12262 v h) b7 (neg2 b91) b40 (neg2 b64) (neg2 b42) b36
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b89 : v 89 := u5x1 (d10730 v h) b29 b35 b34 b36
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b6 : v 6 := u4x2 (d11676 v h) (neg2 b78) (neg2 b64) (neg2 b50)
  have b70 : v 70 := u4x3 h.g22.c3946 (neg2 b89) b40 (neg2 b62)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  exact u4x4 h.g45.c8049 (neg2 b70) b48 b34 b84

theorem d12264 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 48 ∨ v 7 ∨ ¬ v 29 ∨ v 71 ∨ v 91 ∨ v 40 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b76 : ¬ v 76 := u4x0 h.g25.c4264 b48 (neg2 b56) b68
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b75 : v 75 := u4x2 h.g28.c4743 (neg2 b56) b43 b36
  have b62 : ¬ v 62 := u4x0 h.g29.c4905 b36 b76 b43
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b69 : ¬ v 69 := u4x0 h.g41.c7531 b40 (neg2 b75) b91
  have b85 : ¬ v 85 := u5x0 h.g21.c3835 b36 b40 b63 b70
  have b78 : ¬ v 78 := u5x0 h.g25.c4312 b43 (neg2 b56) b62 b69
  exact u4x4 h.g45.c8056 b7 b71 b78 b85

theorem d12265 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 43 ∨ v 48 ∨ v 7 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b91 : ¬ v 91 := u5x0 (d12263 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b56 : ¬ v 56 := u9x0 (d12264 v h) b48 b7 (neg2 b29) b71 b91 b40 (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b62 : ¬ v 62 := u5x3 h.g22.c3838 (neg2 b85) b36 b40 b70
  have b63 : v 63 := u5x3 h.g21.c3835 (neg2 b85) b36 b40 b70
  have b57 : ¬ v 57 := u4x1 (d11565 v h) (neg2 b64) b56 (neg2 b85)
  have b76 : v 76 := u4x2 h.g30.c4932 (neg2 b63) b43 b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3539 b36 b40 b57
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b4 : ¬ v 4 := u6x5 (d9051 v h) (neg2 b82) b35 b69 (neg2 b32) b62
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  exact u4x4 h.g3.c415 (neg2 b32) (neg2 b46) (neg2 b33) (neg2 b47)

theorem d12266 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 43 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u5x0 (d12263 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b78 : v 78 := u8x0 (d12265 v h) b43 b48 b7 (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b56 : ¬ v 56 := u9x0 (d12264 v h) b48 b7 (neg2 b29) b71 b91 b40 (neg2 b42) b36
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b55 : v 55 := u4x3 (d11569 v h) (neg2 b64) b62 (neg2 b78)
  have b41 : v 41 := u4x1 h.g44.c7839 (neg2 b55) b34 b48
  have b75 : v 75 := u4x2 h.g28.c4716 (neg2 b55) b36 b43
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  have b83 : v 83 := u4x2 h.g48.c8479 (neg2 b61) b35 b90
  have b54 : ¬ v 54 := u5x3 (d9221 v h) b35 (neg2 b61) b90 b34
  have b13 : v 13 := u4x0 h.g42.c7620 b34 (neg2 b83) b48
  have b27 : v 27 := u4x0 h.g43.c7674 b34 (neg2 b83) b48
  have b57 : ¬ v 57 := u5x3 h.g5.c688 (neg2 b77) b7 b54 b68
  have b14 : ¬ v 14 := u4x2 h.g1.c210 (neg2 b13) (neg2 b41) (neg2 b42)
  have b12 : ¬ v 12 := u4x1 h.g0.c19 (neg2 b5) (neg2 b6) (neg2 b13)
  have b28 : ¬ v 28 := u4x2 h.g3.c357 (neg2 b27) (neg2 b41) (neg2 b42)
  have b26 : ¬ v 26 := u4x1 h.g0.c61 (neg2 b5) (neg2 b6) (neg2 b27)
  have b8 : v 8 := u4x0 h.g8.c1110 b12 b57 b14
  have b22 : v 22 := u5x1 h.g13.c2676 (neg2 b78) b26 b62 b28
  exact u4x4 h.g1.c152 (neg2 b8) (neg2 b22) (neg2 b13) (neg2 b27)

theorem d12267 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 5 ∨ v 7 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b91 : ¬ v 91 := u5x0 (d12263 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b56 : ¬ v 56 := u9x0 (d12264 v h) b48 b7 (neg2 b29) b71 b91 b40 (neg2 b42) b36
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b78 : v 78 := u8x0 (d12265 v h) b43 b48 b7 (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b62 : v 62 := u8x0 (d12266 v h) b43 (neg2 b5) b7 (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b69 : ¬ v 69 := u4x3 h.g19.c3542 b36 b40 (neg2 b62)
  have b89 : ¬ v 89 := u5x0 h.g22.c3928 b40 b56 (neg2 b62) b70
  have b75 : ¬ v 75 := u4x2 h.g40.c7342 (neg2 b62) b40 b90
  have b55 : v 55 := u5x2 h.g25.c4309 (neg2 b78) b43 b48 b69
  exact u4x4 h.g28.c4714 (neg2 b55) b36 b75 b89

theorem d12268 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 7 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b91 : ¬ v 91 := u5x0 (d12263 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b56 : ¬ v 56 := u9x0 (d12264 v h) b48 b7 (neg2 b29) b71 b91 b40 (neg2 b42) b36
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b43 : v 43 := u7x0 (d12267 v h) (neg2 b5) b7 (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b82 : ¬ v 82 := u4x0 h.g17.c3276 b33 b34 b35
  have b61 : ¬ v 61 := u4x0 h.g40.c7324 b33 b40 b90
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  exact u4x4 h.g5.c687 (neg2 b77) b7 b54 b61

theorem d12269 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b91 : ¬ v 91 := u5x0 (d12263 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b5 : ¬ v 5 := u6x0 (d12268 v h) b7 (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b33 : v 33 := u5x2 h.g40.c7399 (neg2 b64) b5 b84 b91
  have b75 : ¬ v 75 := u5x2 h.g40.c7390 (neg2 b64) b5 b84 b91
  have b61 : v 61 := u5x3 h.g6.c703 (neg2 b77) b7 b5 b68
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b56 : ¬ v 56 := u5x0 h.g28.c4742 b43 b75 b36 (neg2 b85)
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  exact u4x4 h.g48.c8479 (neg2 b61) b35 b83 b90

theorem d12270 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b91 : ¬ v 91 := u5x0 (d12263 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b7 : v 7 := u5x0 (d12269 v h) (neg2 b49) (neg2 b64) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b56 : ¬ v 56 := u7x1 (d12259 v h) (neg2 b7) (neg2 b49) (neg2 b64) (neg2 b47) b34 (neg2 b42)
  have b48 : ¬ v 48 := u4x1 h.g1.c126 (neg2 b6) (neg2 b7) (neg2 b49)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  exact u5x5 h.g21.c3823 (neg2 b85) b36 b56 b41 b70

theorem d12271 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 41 ∨ v 40 ∨ v 5 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b33 : v 33 := u5x2 h.g40.c7399 (neg2 b64) b5 b84 b91
  have b76 : ¬ v 76 := u4x0 h.g21.c3787 b41 b40 b68
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  exact u4x4 (d11553 v h) (neg2 b64) b63 b5 (neg2 b85)

theorem d12272 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b6 : v 6 := u4x2 (d12143 v h) (neg2 b64) b5 b40
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b69 : ¬ v 69 := u4x3 h.g19.c3545 b36 b40 b41
  have b91 : v 91 := u7x0 (d12271 v h) b41 b40 b5 (neg2 b64) (neg2 b42) b36
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  have b57 : ¬ v 57 := u4x2 h.g6.c842 (neg2 b82) b5 (neg2 b64)
  have b71 : ¬ v 71 := u6x3 (d10733 v h) (neg2 b62) b84 b40 b34 b36
  have b43 : v 43 := u4x0 h.g23.c4017 (neg2 b56) b57 b49
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u3x3 (d10810 v h) b29 (neg2 b85) b36

theorem d12273 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 40 ∨ v 5 ∨ ¬ v 7 ∨ v 49 ∨ ¬ v 64 ∨ v 35 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b6 : v 6 := u4x2 h.g6.c845 (neg2 b82) b5 (neg2 b64)
  have b57 : ¬ v 57 := u4x2 h.g6.c842 (neg2 b82) b5 (neg2 b64)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b43 : v 43 := u4x0 h.g23.c4017 (neg2 b56) b57 b49
  have b48 : v 48 := u4x1 h.g44.c7866 (neg2 b56) b34 b41
  exact u5x5 (d11520 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)

theorem d12274 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 7 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b40 : v 40 := u6x0 (d12272 v h) b5 (neg2 b7) (neg2 b64) (neg2 b42) b36
  have b56 : ¬ v 56 := u9x0 (d12273 v h) (neg2 b40) b5 (neg2 b7) b49 (neg2 b64) b35 b34 (neg2 b42)
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b33 : v 33 := u5x2 h.g40.c7399 (neg2 b64) b5 b84 b91
  have b75 : ¬ v 75 := u5x2 h.g40.c7390 (neg2 b64) b5 b84 b91
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b55 : ¬ v 55 := u4x0 h.g28.c4716 b36 b75 b43
  have b54 : ¬ v 54 := u7x0 (d10315 v h) b49 b34 b41 b71 b35 b5
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : v 61 := u4x3 h.g25.c4278 (neg2 b77) b49 b54
  exact u4x4 h.g48.c8479 (neg2 b61) b35 b83 b90

theorem d12275 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 7 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d12274 v h) (neg2 b7) (neg2 b64) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b75 : ¬ v 75 := u4x0 h.g21.c3760 b40 b41 b68
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  exact u5x5 h.g43.c7794 (neg2 b54) b34 b75 b41 b48

theorem d12276 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 56 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 47 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  exact u4x4 h.g44.c7866 (neg2 b56) b48 b34 b41

theorem d12277 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12274 v h) (neg2 b7) (neg2 b64) (neg2 b42) b36
  have b91 : v 91 := u5x0 (d12275 v h) (neg2 b7) (neg2 b64) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b4 : ¬ v 4 := u7x0 (d10929 v h) (neg2 b47) (neg2 b33) (neg2 b42) (neg2 b56) (neg2 b7) (neg2 b5)
  have b6 : ¬ v 6 := u7x0 (d12276 v h) (neg2 b56) (neg2 b5) (neg2 b7) (neg2 b47) b34 (neg2 b42)
  have b76 : ¬ v 76 := u4x0 h.g5.c665 b6 b54 (neg2 b64)
  have b50 : ¬ v 50 := u4x1 h.g4.c512 b4 b6 (neg2 b64)
  have b90 : ¬ v 90 := u5x4 h.g44.c7886 (neg2 b64) b6 b34 b84
  have b57 : ¬ v 57 := u4x1 (d11643 v h) b76 b36 b90
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b43 : v 43 := u4x0 h.g23.c4017 (neg2 b56) b57 b49
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12278 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 33 ∨ ¬ v 78 ∨ v 7 ∨ ¬ v 64 ∨ v 84 ∨ ¬ v 47 ∨ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b50 : ¬ v 50 := u4x0 (d11674 v h) (neg2 b78) b6 b7
  have b91 : v 91 := u5x4 h.g44.c7885 (neg2 b64) b6 b34 b84
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b77 : ¬ v 77 := u5x0 h.g5.c692 b7 b54 b6 (neg2 b64)
  exact u4x4 (d11592 v h) (neg2 b64) b77 b43 (neg2 b78)

theorem d12279 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 5 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x0 (d12277 v h) (neg2 b64) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b6 : v 6 := u9x0 (d12278 v h) (neg2 b33) (neg2 b78) b7 (neg2 b64) b84 (neg2 b47) b35 b34
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b77 : ¬ v 77 := u4x0 h.g25.c4293 b49 (neg2 b56) b48
  have b63 : ¬ v 63 := u6x1 (d12168 v h) (neg2 b56) b68 b48 b49 b34
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b91 : v 91 := u4x0 (d11595 v h) (neg2 b64) b77 b36
  have b50 : ¬ v 50 := u5x2 h.g8.c1073 (neg2 b91) b7 b63 (neg2 b64)
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u4x4 h.g15.c3042 b29 b50 b34 b35

theorem d12280 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u4x0 (d12277 v h) (neg2 b64) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b56 : ¬ v 56 := u5x0 (d12279 v h) (neg2 b5) (neg2 b64) (neg2 b42) b36
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b91 : ¬ v 91 := u4x0 h.g19.c3501 b35 b56 b34
  have b6 : v 6 := u5x1 h.g44.c7885 (neg2 b64) b34 b84 b91
  have b77 : v 77 := u4x2 (d11595 v h) b91 (neg2 b64) b36
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b54 : v 54 := u4x2 h.g25.c4284 (neg2 b77) b49 b48
  have b83 : ¬ v 83 := u4x0 h.g17.c3294 b34 (neg2 b54) b35
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b61 : ¬ v 61 := u5x1 (d9221 v h) b35 b90 (neg2 b54) b34
  have b57 : ¬ v 57 := u5x0 h.g48.c8373 b7 b35 b83 b49
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b50 : ¬ v 50 := u4x2 h.g6.c696 (neg2 b77) b7 b61
  have b43 : v 43 := u4x0 h.g22.c4008 b50 b57 b49
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12281 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u4x0 (d12277 v h) (neg2 b64) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b5 : ¬ v 5 := u4x0 (d12280 v h) (neg2 b64) (neg2 b42) b36
  have b57 : ¬ v 57 := u4x0 (d11652 v h) (neg2 b78) b5 b7
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b29 : v 29 := u4x3 (d11709 v h) (neg2 b64) b91 b36
  have b33 : v 33 := u5x2 h.g40.c7399 (neg2 b64) b5 b84 b91
  have b75 : ¬ v 75 := u5x2 h.g40.c7390 (neg2 b64) b5 b84 b91
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b50 : ¬ v 50 := u4x0 (d11722 v h) b75 b43 b36
  exact u4x4 h.g22.c4008 b43 b50 b57 b49

theorem d12282 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u4x0 (d12270 v h) (neg2 b64) (neg2 b42) b36
  have b7 : ¬ v 7 := u4x0 (d12277 v h) (neg2 b64) (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b5 : ¬ v 5 := u4x0 (d12280 v h) (neg2 b64) (neg2 b42) b36
  have b6 : v 6 := u4x2 (d11673 v h) b5 (neg2 b78) b7
  have b91 : v 91 := u4x0 (d12281 v h) (neg2 b64) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b40 : v 40 := u6x3 (d12260 v h) b5 b7 (neg2 b91) (neg2 b42) b36
  have b77 : ¬ v 77 := u4x0 h.g25.c4281 b49 b54 (neg2 b63)
  have b45 : v 45 := u4x0 h.g23.c4074 (neg2 b56) (neg2 b63) b49
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  have b85 : ¬ v 85 := u4x0 (d11588 v h) (neg2 b64) b36 b77
  have b48 : ¬ v 48 := u7x6 (d11497 v h) (neg2 b45) (neg2 b6) b85 (neg2 b33) (neg2 b47) (neg2 b40)
  exact u4x4 h.g44.c7863 (neg2 b56) b48 b34 (neg2 b83)

theorem d12283 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 5 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b57 : ¬ v 57 := u4x3 h.g8.c1086 (neg2 b91) b7 b5
  have b63 : v 63 := u4x3 h.g8.c1083 (neg2 b91) b7 b5
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b83 : v 83 := u4x3 h.g49.c8535 (neg2 b63) b49 b35
  exact u4x4 h.g17.c3285 (neg2 b83) b34 b55 b35

theorem d12284 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 7 ∨ v 5 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b48 : v 48 := u4x1 h.g44.c7863 (neg2 b56) b34 (neg2 b83)
  have b55 : v 55 := u4x2 h.g17.c3285 (neg2 b83) b34 b35
  have b41 : v 41 := u4x2 h.g19.c3535 b36 (neg2 b55) b64
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b71 : v 71 := u9x0 (d12146 v h) (neg2 b56) b5 b6 b84 (neg2 b33) b40 b34 b36
  have b85 : v 85 := u4x3 h.g42.c7591 b6 b34 (neg2 b83)
  exact u3x3 (d11692 v h) (neg2 b71) (neg2 b85) b36

theorem d12286 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 5 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b7 : v 7 := u6x0 (d12283 v h) b5 b49 (neg2 b91) (neg2 b42) b36
  have b83 : ¬ v 83 := u6x0 (d12284 v h) (neg2 b7) b5 (neg2 b91) (neg2 b42) b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8480 b35 b83 (neg2 b91)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b43 : v 43 := u5x1 h.g24.c4116 (neg2 b71) b54 b61 b49
  have b68 : v 68 := u4x1 (d11617 v h) (neg2 b71) b61 b5
  have b69 : ¬ v 69 := u5x4 h.g20.c3629 (neg2 b71) b36 b54 b61
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  have b90 : ¬ v 90 := u4x3 h.g45.c7994 (neg2 b68) b34 b84
  have b62 : v 62 := u4x2 h.g6.c838 (neg2 b82) b5 b69
  exact u4x4 h.g30.c4921 (neg2 b62) b36 b29 b90

theorem d12287 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b7 : v 7 := u6x0 (d12283 v h) b5 b49 (neg2 b91) (neg2 b42) b36
  have b83 : ¬ v 83 := u6x0 (d12284 v h) (neg2 b7) b5 (neg2 b91) (neg2 b42) b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8480 b35 b83 (neg2 b91)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b71 : ¬ v 71 := u6x0 (d12286 v h) b5 b49 (neg2 b91) (neg2 b42) b36
  have b89 : ¬ v 89 := u4x3 h.g38.c7088 b5 b71 (neg2 b82)
  have b85 : v 85 := u4x3 h.g38.c7087 b5 b71 (neg2 b82)
  have b29 : v 29 := u5x0 (d10730 v h) b89 b35 b34 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b70 : v 70 := u4x2 (d11554 v h) b63 b5 (neg2 b85)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b57 : ¬ v 57 := u4x2 h.g6.c841 (neg2 b82) b5 b69
  exact u4x4 h.g23.c4016 b43 (neg2 b56) b57 (neg2 b70)

theorem d12288 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d12287 v h) b49 (neg2 b91) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b82 : v 82 := u4x3 h.g47.c8346 (neg2 b56) b49 b35
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b48 : v 48 := u4x2 h.g23.c4021 b43 (neg2 b56) b64
  have b63 : ¬ v 63 := u4x2 h.g23.c4020 b43 (neg2 b56) b49
  have b57 : v 57 := u4x2 h.g23.c4017 b43 (neg2 b56) b49
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b7 : v 7 := u7x4 (d10955 v h) b35 (neg2 b57) b6 b34 (neg2 b85) b49
  have b77 : v 77 := u4x2 h.g31.c5121 (neg2 b70) b43 b36
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b61 : v 61 := u4x3 h.g25.c4287 (neg2 b77) b49 (neg2 b56)
  have b62 : ¬ v 62 := u4x2 h.g19.c3541 b36 b40 b64
  have b69 : ¬ v 69 := u5x4 h.g21.c3836 (neg2 b85) b36 b40 b63
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b26 : v 26 := u4x1 h.g14.c2782 (neg2 b82) b62 b69
  have b50 : ¬ v 50 := u5x2 h.g7.c859 (neg2 b83) b6 (neg2 b57) b69
  have b27 : ¬ v 27 := u4x2 h.g3.c376 (neg2 b26) (neg2 b47) (neg2 b48)
  have b22 : ¬ v 22 := u4x0 h.g2.c319 (neg2 b29) (neg2 b26) (neg2 b33)
  exact u4x4 h.g12.c2392 b22 b50 b27 b64

theorem d12289 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ v 85 ∨ ¬ v 5 ∨ ¬ v 56 ∨ ¬ v 47 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b48 : v 48 := u4x1 h.g44.c7863 (neg2 b56) b34 (neg2 b83)
  have b6 : v 6 := u4x0 h.g42.c7591 b34 (neg2 b83) b85
  exact u4x4 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6) (neg2 b48)

theorem d12290 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 63 ∨ ¬ v 5 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 47 ∨ v 35 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b48 : ¬ v 48 := u4x3 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b6)
  have b7 : ¬ v 7 := u7x3 (d12276 v h) (neg2 b6) (neg2 b56) (neg2 b5) (neg2 b47) b34 (neg2 b42)
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b50 : ¬ v 50 := u4x2 h.g8.c1074 (neg2 b91) b7 b63
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u4x4 h.g15.c3042 b29 b50 b34 b35

theorem d12291 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 49 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b85 : ¬ v 85 := u5x0 (d12288 v h) b49 (neg2 b91) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12287 v h) b49 (neg2 b91) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b83 : ¬ v 83 := u6x0 (d12289 v h) b85 (neg2 b5) (neg2 b56) (neg2 b47) b34
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b6 : ¬ v 6 := u9x0 (d12290 v h) b63 (neg2 b5) b49 (neg2 b91) (neg2 b47) b35 b34 (neg2 b42)
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b43 : v 43 := u4x0 h.g23.c4023 (neg2 b56) b48 b49
  have b46 : v 46 := u4x0 h.g23.c4104 (neg2 b56) b48 b49
  have b71 : ¬ v 71 := u4x0 (d11659 v h) b54 b68 b6
  have b40 : v 40 := u10x4 (d10731 v h) b35 (neg2 b78) b83 b6 b34 b36 (neg2 b43) b49 b70
  have b4 : ¬ v 4 := u4x0 h.g1.c121 (neg2 b46) (neg2 b5) (neg2 b47)
  have b39 : ¬ v 39 := u4x0 h.g4.c436 (neg2 b46) (neg2 b40) (neg2 b47)
  exact u4x4 h.g34.c6442 b4 b71 b39 b85

theorem d12292 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b33 : v 33 := u4x2 h.g19.c3519 (neg2 b91) b35 b34
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b5 : v 5 := u5x0 (d12287 v h) b49 (neg2 b91) (neg2 b42) b36
  have b85 : ¬ v 85 := u5x0 (d12288 v h) b49 (neg2 b91) (neg2 b42) b36
  have b83 : ¬ v 83 := u6x0 (d12289 v h) b85 (neg2 b5) (neg2 b56) (neg2 b47) b34
  have b61 : ¬ v 61 := u4x0 h.g48.c8480 b35 b83 (neg2 b91)
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  have b6 : ¬ v 6 := u9x0 (d12290 v h) b63 (neg2 b5) b49 (neg2 b91) (neg2 b47) b35 b34 (neg2 b42)
  have b41 : v 41 := u4x2 h.g42.c7594 b6 b34 b85
  have b48 : v 48 := u5x0 (d12291 v h) b49 (neg2 b91) (neg2 b42) b36
  have b70 : v 70 := u2x0 (d11304 v h) (neg2 b48)
  have b45 : v 45 := u4x1 h.g34.c6411 (neg2 b70) b77 b84
  have b3 : ¬ v 3 := u4x0 h.g1.c118 (neg2 b45) (neg2 b5) (neg2 b47)
  have b31 : ¬ v 31 := u4x0 h.g3.c412 (neg2 b45) (neg2 b33) (neg2 b47)
  have b38 : ¬ v 38 := u4x0 h.g4.c434 (neg2 b45) (neg2 b41) (neg2 b48)
  exact u4x4 h.g33.c5812 b3 b31 b38 b85

theorem d12293 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g19.c3510 (neg2 b91) b35 b34
  have b56 : v 56 := u4x2 h.g19.c3501 (neg2 b91) b35 b34
  have b49 : v 49 := u4x0 (d12292 v h) (neg2 b91) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b83 : ¬ v 83 := u4x3 h.g44.c7863 (neg2 b56) b48 b34
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b71 : ¬ v 71 := u4x1 (d11645 v h) (neg2 b57) b68 b54
  have b7 : v 7 := u5x1 h.g48.c8372 (neg2 b57) b35 b83 (neg2 b91)
  have b85 : ¬ v 85 := u4x2 (d11636 v h) b76 (neg2 b57) b36
  have b5 : v 5 := u4x0 h.g38.c7090 b71 b40 b85
  exact u4x4 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b7) (neg2 b49)

theorem d12294 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ v 7 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b71 : ¬ v 71 := u4x1 (d11645 v h) (neg2 b57) b68 b54
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b29 : ¬ v 29 := u9x3 (d12264 v h) (neg2 b56) b48 b7 b71 b91 b40 (neg2 b42) b36
  have b85 : ¬ v 85 := u4x2 (d11636 v h) b76 (neg2 b57) b36
  have b69 : ¬ v 69 := u5x0 h.g41.c7516 b40 b77 b84 b91
  have b50 : v 50 := u4x1 h.g15.c3042 b29 b34 b35
  have b78 : v 78 := u4x2 h.g45.c8056 b7 b71 b85
  exact u4x4 (d11655 v h) (neg2 b57) b69 (neg2 b78) (neg2 b50)

theorem d12295 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b90 : ¬ v 90 := u5x0 (d12294 v h) b7 (neg2 b49) (neg2 b42) b36
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b83 : v 83 := u5x3 h.g48.c8371 (neg2 b57) b7 b35 b90
  have b54 : v 54 := u4x2 h.g25.c4255 (neg2 b76) b48 b68
  exact u4x4 h.g43.c7809 (neg2 b54) b34 (neg2 b83) b48

theorem d12296 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u4x0 h.g4.c440 (neg2 b47) (neg2 b42) (neg2 b49)
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b57 : v 57 := u4x2 h.g19.c3538 b36 b40 b64
  have b48 : ¬ v 48 := u4x1 h.g4.c441 (neg2 b41) (neg2 b42) (neg2 b49)
  have b7 : v 7 := u4x0 (d12295 v h) (neg2 b49) (neg2 b42) b36
  have b5 : ¬ v 5 := u4x0 h.g1.c125 (neg2 b47) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b33 : v 33 := u8x5 (d11966 v h) b5 b84 (neg2 b57) b40 b48 b6 b36
  exact u10x10 (d11914 v h) b64 b35 b40 b5 b48 (neg2 b33) b6 (neg2 b49) (neg2 b42) b36

theorem d12297 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 48 ∨ v 5 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b78 : v 78 := u5x2 (d10391 v h) (neg2 b57) b68 b5 b70
  have b71 : ¬ v 71 := u4x1 (d11634 v h) (neg2 b57) b68 b5
  have b85 : ¬ v 85 := u4x2 (d11658 v h) (neg2 b57) b5 b70
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  exact u4x4 h.g25.c4284 (neg2 b77) b49 b54 b48

theorem d12298 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 5 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : ¬ v 48 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b57 : ¬ v 57 := u5x0 (d12297 v h) b48 b5 (neg2 b42) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b89 : ¬ v 89 := u4x0 h.g8.c1027 b5 b63 b70
  exact u4x4 (d11741 v h) b75 (neg2 b50) b89 b36

theorem d12299 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 5 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b48 : v 48 := u4x0 (d12298 v h) b5 (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b41 : ¬ v 41 := u4x2 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b48)
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b75 : ¬ v 75 := u4x0 h.g5.c649 b5 b61 b68
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b7 : v 7 := u4x3 h.g8.c1029 (neg2 b89) b5 b63
  exact u5x5 (d11520 v h) (neg2 b43) b41 (neg2 b7) (neg2 b40) (neg2 b48)

theorem d12300 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 7 ∨ v 71 ∨ v 75 ∨ ¬ v 48 ∨ v 5 ∨ ¬ v 47 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b40 : v 40 := u4x2 h.g38.c7091 b5 b71 (neg2 b89)
  have b41 : v 41 := u5x1 (d11520 v h) (neg2 b43) (neg2 b7) (neg2 b40) (neg2 b48)
  exact u4x4 h.g4.c439 (neg2 b40) (neg2 b47) (neg2 b41) (neg2 b48)

theorem d12301 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b48 : v 48 := u4x0 (d12298 v h) b5 (neg2 b42) b36
  have b57 : v 57 := u4x0 (d12299 v h) b5 (neg2 b42) b36
  have b75 : ¬ v 75 := u4x0 h.g5.c652 b5 (neg2 b57) b68
  have b71 : ¬ v 71 := u4x1 (d11634 v h) (neg2 b57) b68 b5
  have b7 : v 7 := u5x2 (d10379 v h) (neg2 b57) b68 b49 b5
  have b50 : ¬ v 50 := u8x0 (d12300 v h) (neg2 b7) b71 b75 (neg2 b48) b5 (neg2 b47) b36
  have b41 : v 41 := u4x2 h.g19.c3526 b36 b50 b64
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  exact u5x5 h.g5.c679 (neg2 b76) b6 b5 (neg2 b57) b68

theorem d12302 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 71 ∨ v 75 ∨ v 40 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b55 : ¬ v 55 := u4x0 h.g28.c4715 b36 b75 (neg2 b85)
  have b54 : v 54 := u5x2 h.g5.c661 (neg2 b76) b6 (neg2 b57) b68
  have b83 : ¬ v 83 := u4x0 h.g17.c3285 b34 b55 b35
  have b32 : v 32 := u4x0 h.g16.c3132 (neg2 b54) b34 b35
  have b82 : v 82 := u4x2 h.g47.c8292 (neg2 b54) b35 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8535 b49 b35 b83
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  have b69 : ¬ v 69 := u5x4 h.g21.c3836 (neg2 b85) b36 b40 b63
  have b46 : ¬ v 46 := u4x1 h.g3.c415 (neg2 b32) (neg2 b33) (neg2 b47)
  have b4 : ¬ v 4 := u4x0 h.g0.c79 (neg2 b32) (neg2 b5) (neg2 b33)
  have b78 : ¬ v 78 := u4x2 (d11572 v h) (neg2 b57) b69 b55
  exact u4x4 h.g34.c6438 b4 b71 b78 b46

theorem d12303 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ ¬ v 7 ∨ v 75 ∨ v 40 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u8x0 (d12302 v h) b71 b75 b40 (neg2 b57) b6 (neg2 b42) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b43 : v 43 := u12x9 (d10967 v h) b35 (neg2 b42) (neg2 b78) b83 (neg2 b41) b6 b34 (neg2 b7) b36 b49 (neg2 b5)
  have b33 : ¬ v 33 := u4x2 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b47)
  have b89 : ¬ v 89 := u4x0 h.g18.c3465 b33 b34 b35
  have b69 : ¬ v 69 := u4x0 h.g41.c7540 b40 b33 b91
  have b55 : ¬ v 55 := u4x0 h.g28.c4714 b36 b75 b89
  exact u4x4 (d11572 v h) (neg2 b57) b69 (neg2 b78) b55

theorem d12304 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b54 : v 54 := u4x1 (d11659 v h) (neg2 b71) b68 b6
  have b90 : v 90 := u4x2 (d11629 v h) (neg2 b57) (neg2 b71) b36
  exact u4x4 h.g18.c3483 (neg2 b90) b34 (neg2 b54) b35

theorem d12305 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 40 ∨ ¬ v 41 ∨ ¬ v 29 ∨ ¬ v 57 ∨ v 6 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b71 : ¬ v 71 := u5x0 (d12304 v h) (neg2 b57) b6 (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b85 : ¬ v 85 := u8x0 (d12302 v h) b71 b75 b40 (neg2 b57) b6 (neg2 b42) b36
  have b7 : ¬ v 7 := u10x1 (d12303 v h) b71 b75 b40 (neg2 b41) (neg2 b29) (neg2 b57) b6 (neg2 b42) b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  exact u5x5 h.g48.c8373 (neg2 b57) b7 b35 b83 b49

theorem d12306 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ ¬ v 57 ∨ ¬ v 48 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : ¬ v 50 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b41 : v 41 := u4x2 h.g19.c3526 b36 b50 b64
  have b40 : ¬ v 40 := u4x0 h.g4.c439 (neg2 b47) (neg2 b41) (neg2 b48)
  have b75 : v 75 := u8x0 (d12305 v h) b40 (neg2 b41) (neg2 b29) (neg2 b57) b6 (neg2 b42) b36
  have b61 : v 61 := u4x2 h.g21.c3754 (neg2 b75) b40 b68
  have b33 : v 33 := u5x2 (d9186 v h) b35 (neg2 b75) (neg2 b61) b34
  have b83 : v 83 := u4x2 h.g48.c8481 (neg2 b61) b35 b49
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b54 : ¬ v 54 := u4x2 h.g17.c3294 (neg2 b83) b34 b35
  have b76 : v 76 := u4x1 (d11640 v h) (neg2 b57) b43 b36
  exact u4x4 h.g5.c664 (neg2 b76) b6 b54 b68

theorem d12307 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 48 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b91 : ¬ v 91 := u3x0 (d12293 v h) (neg2 b42) b36
  have b68 : ¬ v 68 := u4x0 h.g45.c7993 b34 b84 b91
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b71 : ¬ v 71 := u5x0 (d12304 v h) (neg2 b57) b6 (neg2 b42) b36
  have b50 : v 50 := u5x0 (d12306 v h) (neg2 b57) (neg2 b48) (neg2 b42) b36
  have b76 : ¬ v 76 := u4x0 h.g5.c673 b6 (neg2 b50) b68
  have b85 : ¬ v 85 := u4x2 (d11636 v h) b76 (neg2 b57) b36
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b78 : v 78 := u4x2 h.g42.c7588 b6 b34 b85
  have b83 : ¬ v 83 := u4x2 h.g42.c7573 b6 b71 b85
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b69 : v 69 := u4x0 (d11666 v h) (neg2 b78) b6 (neg2 b50)
  have b61 : ¬ v 61 := u4x0 h.g48.c8481 b35 b83 b49
  have b77 : ¬ v 77 := u4x0 h.g25.c4278 b49 b54 b61
  exact u4x4 h.g31.c5092 (neg2 b69) b36 b77 b91

theorem d12308 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b6 : ¬ v 6 := u4x2 h.g1.c124 (neg2 b5) (neg2 b47) (neg2 b48)
  have b57 : ¬ v 57 := u4x0 (d12307 v h) (neg2 b48) (neg2 b42) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  exact u4x4 (d11587 v h) b55 (neg2 b78) b6 b7

theorem d12309 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b48 : ¬ v 48 := u3x0 (d12308 v h) (neg2 b42) b36
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3529 b36 b57 b64
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b40 : v 40 := u4x1 h.g19.c3538 b36 b57 b64
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b78 : v 78 := u4x2 h.g46.c8076 b7 b35 b49
  have b82 : v 82 := u5x3 h.g47.c8184 (neg2 b50) b7 b35 b49
  have b43 : v 43 := u5x1 h.g25.c4311 (neg2 b78) b55 b48 b49
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b33 : v 33 := u4x1 h.g17.c3276 (neg2 b82) b34 b35
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12310 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 78 ∨ ¬ v 57 ∨ v 48 ∨ ¬ v 5 ∨ v 49 ∨ v 35 ∨ v 34 ∨ ¬ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b7 : ¬ v 7 := u4x2 h.g0.c104 (neg2 b5) (neg2 b40) (neg2 b42)
  have b83 : v 83 := u5x3 h.g48.c8373 (neg2 b57) b7 b35 b49
  have b55 : v 55 := u4x2 (d11581 v h) (neg2 b78) (neg2 b57) b7
  have b6 : v 6 := u4x0 h.g42.c7593 b34 (neg2 b83) b48
  have b41 : v 41 := u5x1 h.g44.c7836 (neg2 b55) b34 (neg2 b83) b48
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12311 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 78 ∨ ¬ v 57 ∨ v 48 ∨ v 49 ∨ v 64 ∨ ¬ v 47 ∨ v 35 ∨ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : v 83 := u5x3 h.g48.c8373 (neg2 b57) b7 b35 b49
  have b50 : ¬ v 50 := u4x0 (d11582 v h) (neg2 b57) b7 (neg2 b78)
  have b33 : v 33 := u4x2 h.g17.c3303 (neg2 b83) b34 b35
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12312 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr z))
  have b57 : v 57 := u3x0 (d12309 v h) (neg2 b42) b36
  have b84 : ¬ v 84 := u3x0 (d12258 v h) (neg2 b42) b36
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u3x0 (d12308 v h) (neg2 b42) b36
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b47 : v 47 := u3x0 (d12248 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b40 : ¬ v 40 := u9x0 (d12310 v h) (neg2 b78) (neg2 b57) b48 (neg2 b5) b49 b35 b34 (neg2 b42)
  have b41 : v 41 := u4x2 h.g19.c3544 b36 b40 b64
  have b7 : v 7 := u9x0 (d12311 v h) (neg2 b78) (neg2 b57) b48 b49 b64 (neg2 b47) b35 b34
  have b6 : ¬ v 6 := u4x0 h.g0.c105 (neg2 b41) (neg2 b7) (neg2 b42)
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b43 : ¬ v 43 := u10x7 (d10731 v h) b35 (neg2 b78) b83 b6 b40 b34 b36 b49 b70
  exact u8x8 (d11906 v h) b43 (neg2 b57) b35 b40 b6 b48 b49 b36

theorem d12313 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr z)
  have b34 : ¬ v 34 := u3x0 (d12042 v h) (neg2 b42) b36
  have b35 : ¬ v 35 := u3x0 (d12178 v h) (neg2 b42) b36
  have b64 : ¬ v 64 := u3x0 (d12282 v h) (neg2 b42) b36
  have b49 : ¬ v 49 := u3x0 (d12296 v h) (neg2 b42) b36
  have b5 : v 5 := u3x0 (d12301 v h) (neg2 b42) b36
  have b48 : ¬ v 48 := u3x0 (d12308 v h) (neg2 b42) b36
  have b78 : ¬ v 78 := u3x0 (d12312 v h) (neg2 b42) b36
  have b6 : v 6 := u4x0 h.g42.c7590 b34 b78 b48
  have b7 : v 7 := u4x0 h.g46.c8076 b35 b78 b49
  have b40 : ¬ v 40 := u4x1 h.g0.c104 (neg2 b5) (neg2 b7) (neg2 b42)
  have b41 : ¬ v 41 := u4x1 h.g0.c105 (neg2 b6) (neg2 b7) (neg2 b42)
  exact u4x4 h.g19.c3544 b36 b40 b41 b64

theorem d12314 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8487 b35 b42 b49
  have b62 : ¬ v 62 := u4x0 h.g49.c8514 b42 b35 b49
  have b54 : ¬ v 54 := u4x0 h.g47.c8298 b35 b42 b49
  have b55 : ¬ v 55 := u4x0 h.g47.c8325 b42 b35 b49
  have b21 : v 21 := u4x0 h.g46.c8136 b35 b42 b49
  have b28 : v 28 := u4x0 h.g46.c8163 b35 b42 b49
  have b63 : ¬ v 63 := u4x0 h.g49.c8541 b49 b35 b42
  have b56 : ¬ v 56 := u4x0 h.g48.c8352 b49 b35 b42
  have b7 : v 7 := u4x0 h.g46.c8082 b35 b42 b49
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b85 : ¬ v 85 := u5x0 h.g21.c3819 b36 b56 b63 b42
  have b91 : ¬ v 91 := u4x0 h.g22.c3981 b42 b56 b63
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b78 : ¬ v 78 := u4x3 (d11570 v h) b62 b55 b69
  have b6 : v 6 := u4x0 h.g42.c7570 b71 b78 b85
  have b5 : v 5 := u4x0 h.g38.c7084 b71 b78 b85
  have b3 : v 3 := u4x0 h.g32.c5788 b71 b78 b85
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b27 : ¬ v 27 := u4x1 h.g0.c63 (neg2 b6) (neg2 b7) (neg2 b28)
  have b26 : ¬ v 26 := u4x1 h.g0.c62 (neg2 b5) (neg2 b7) (neg2 b28)
  have b24 : ¬ v 24 := u4x1 h.g0.c57 (neg2 b3) (neg2 b7) (neg2 b28)
  have b66 : ¬ v 66 := u5x0 h.g44.c7923 b20 b77 b84 b48
  exact u4x4 h.g12.c2464 b24 b26 b27 b66

theorem d12315 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 81 ∨ ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 49 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b22 : v 22 := u5x1 h.g30.c5038 (neg2 b67) b77 b36 b91
  have b15 : v 15 := u5x1 h.g30.c5011 (neg2 b66) b77 b36 b91
  have b28 : ¬ v 28 := u4x2 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b49)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  have b88 : v 88 := u4x3 h.g46.c8161 b28 b35 b42
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b24 : ¬ v 24 := u7x0 (d8581 v h) (neg2 b4) (neg2 b3) (neg2 b7) (neg2 b6) (neg2 b5) (neg2 b88)
  have b31 : v 31 := u4x1 h.g33.c5861 b24 b81 (neg2 b87)
  have b84 : v 84 := u5x3 h.g34.c6329 (neg2 b67) b24 b77 (neg2 b87)
  have b34 : ¬ v 34 := u4x3 h.g0.c77 (neg2 b3) (neg2 b31) (neg2 b6)
  have b33 : ¬ v 33 := u4x3 h.g0.c76 (neg2 b3) (neg2 b31) (neg2 b5)
  exact u4x4 h.g17.c3330 (neg2 b84) b35 b33 b34

theorem d12316 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 2 ∨ v 77 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b44 : ¬ v 44 := u4x1 h.g1.c116 (neg2 b2) (neg2 b7) (neg2 b49)
  have b43 : v 43 := u5x0 (d12039 v h) b77 b47 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b81 : ¬ v 81 := u5x0 h.g26.c4408 b46 b47 b48 b69
  have b91 : v 91 := u14x0 (d12315 v h) b81 (neg2 b66) (neg2 b67) (neg2 b3) (neg2 b4) (neg2 b43) b77 (neg2 b6) (neg2 b5) (neg2 b7) (neg2 b49) b35 b36
  have b28 : v 28 := u4x0 h.g46.c8162 b35 b42 (neg2 b91)
  have b84 : ¬ v 84 := u5x3 (d8664 v h) b42 b35 b83 (neg2 b91)
  have b23 : ¬ v 23 := u4x1 h.g0.c53 (neg2 b2) (neg2 b7) (neg2 b28)
  exact u5x5 h.g32.c5682 (neg2 b67) b23 b77 b84 b44

theorem d12317 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 77 ∨ ¬ v 6 ∨ v 47 ∨ ¬ v 5 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u4x1 h.g45.c8010 (neg2 b69) b77 b48
  have b40 : v 40 := u4x1 h.g41.c7524 (neg2 b69) b77 b47
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12318 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 3 ∨ v 77 ∨ v 71 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b69 : ¬ v 69 := u6x0 (d12317 v h) b77 (neg2 b6) b47 (neg2 b5) b48
  have b43 : v 43 := u5x0 (d12039 v h) b77 b47 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b46 : ¬ v 46 := u4x1 h.g1.c123 (neg2 b4) (neg2 b7) (neg2 b49)
  have b2 : ¬ v 2 := u11x3 (d12316 v h) b69 (neg2 b3) (neg2 b4) b77 (neg2 b6) (neg2 b5) (neg2 b7) b35 b48 b36
  have b67 : v 67 := u4x3 h.g24.c4111 b46 b47 b48
  have b81 : ¬ v 81 := u5x0 h.g26.c4408 b46 b47 b48 b69
  have b85 : v 85 := u4x3 h.g31.c5140 b2 b71 b78
  have b22 : v 22 := u5x1 h.g30.c5039 (neg2 b67) b77 b36 (neg2 b85)
  have b91 : v 91 := u14x0 (d12315 v h) b81 (neg2 b66) (neg2 b67) (neg2 b3) (neg2 b4) (neg2 b43) b77 (neg2 b6) (neg2 b5) (neg2 b7) (neg2 b49) b35 b36
  have b28 : ¬ v 28 := u4x2 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b49)
  exact u4x4 h.g46.c8162 b28 b35 b42 (neg2 b91)

theorem d12319 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 61 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b43 : v 43 := u5x0 (d12039 v h) b77 b47 b48 b36
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b66 : v 66 := u4x3 h.g23.c4084 b45 b47 b48
  have b4 : ¬ v 4 := u11x0 (d12318 v h) (neg2 b3) b77 b71 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g34.c6436 b4 b71 b78
  have b88 : ¬ v 88 := u4x3 h.g34.c6437 b4 b71 b78
  have b46 : v 46 := u4x3 h.g34.c6438 b4 b71 b78
  have b15 : v 15 := u5x1 h.g30.c5012 (neg2 b66) b77 b36 (neg2 b85)
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b18 : ¬ v 18 := u4x2 h.g2.c297 (neg2 b15) (neg2 b43) (neg2 b46)
  have b22 : ¬ v 22 := u4x0 h.g3.c363 (neg2 b43) (neg2 b28) (neg2 b49)
  have b74 : ¬ v 74 := u5x0 h.g10.c1901 b18 b54 b61 (neg2 b66)
  exact u4x4 h.g27.c4553 b22 b74 b36 (neg2 b85)

theorem d12320 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 54 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b43 : v 43 := u5x0 (d12039 v h) b77 b47 b48 b36
  have b3 : ¬ v 3 := u10x0 (d12319 v h) b61 b54 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g32.c5788 b3 b71 b78
  have b87 : ¬ v 87 := u4x3 h.g32.c5789 b3 b71 b78
  have b64 : ¬ v 64 := u4x1 (d11588 v h) (neg2 b85) b36 b77
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  exact u4x4 h.g10.c1762 b15 b19 b20 b64

theorem d12321 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 90 ∨ ¬ v 61 ∨ v 55 ∨ ¬ v 6 ∨ v 47 ∨ ¬ v 5 ∨ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b82 : ¬ v 82 := u5x0 h.g26.c4417 b47 b55 b48 b69
  have b33 : v 33 := u4x1 h.g40.c7320 (neg2 b61) b83 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  exact u4x4 h.g44.c7860 (neg2 b56) b48 b34 b82

theorem d12322 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 55 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b61 : v 61 := u9x0 (d12320 v h) b54 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b91 : ¬ v 91 := u4x3 h.g48.c8486 (neg2 b61) b35 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3309 b35 b55 (neg2 b61)
  have b69 : v 69 := u9x0 (d12321 v h) (neg2 b90) (neg2 b61) b55 (neg2 b6) b47 (neg2 b5) b35 b48
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b41 : v 41 := u4x3 h.g21.c3798 (neg2 b77) b42 b54
  have b62 : ¬ v 62 := u4x3 h.g21.c3795 (neg2 b77) b42 b54
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b33 : v 33 := u4x2 h.g41.c7542 (neg2 b69) b40 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b68 : ¬ v 68 := u4x0 h.g45.c7995 b34 b84 b48
  have b70 : ¬ v 70 := u5x0 h.g45.c8048 b48 b34 b84 (neg2 b90)
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b21 : v 21 := u8x0 (d11148 v h) (neg2 b82) b62 (neg2 b77) b68 b54 (neg2 b6) (neg2 b5)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  exact u4x4 h.g12.c2356 (neg2 b90) b20 b19 b70

theorem d12323 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 54 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 35 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b33 : v 33 := u4x1 h.g18.c3462 (neg2 b89) (neg2 b61) b35
  have b34 : v 34 := u4x1 h.g18.c3483 (neg2 b90) (neg2 b54) b35
  exact u4x4 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6) (neg2 b34)

theorem d12324 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 82 ∨ ¬ v 34 ∨ ¬ v 54 ∨ ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b44 : ¬ v 44 := u4x1 h.g1.c116 (neg2 b2) (neg2 b7) (neg2 b49)
  have b30 : ¬ v 30 := u4x1 h.g0.c73 (neg2 b2) (neg2 b6) (neg2 b34)
  exact u4x4 h.g32.c5349 (neg2 b54) b30 b82 b44

theorem d12325 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 55 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u9x0 (d12322 v h) b55 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b82 : ¬ v 82 := u5x3 h.g40.c7376 (neg2 b63) b47 b33 (neg2 b89)
  have b40 : v 40 := u4x3 h.g40.c7380 (neg2 b63) b47 b33
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b76 : ¬ v 76 := u4x2 h.g45.c8017 (neg2 b69) b41 b91
  have b50 : v 50 := u4x1 h.g19.c3527 b36 b41 (neg2 b69)
  have b71 : ¬ v 71 := u7x1 (d12004 v h) (neg2 b69) b41 b48 b47 b35 b36
  have b29 : v 29 := u4x2 h.g31.c5110 (neg2 b69) b36 b91
  have b43 : v 43 := u4x1 h.g30.c4932 (neg2 b63) b76 b36
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b86 : ¬ v 86 := u4x3 h.g31.c5141 b2 b71 b78
  have b44 : v 44 := u4x3 h.g31.c5142 b2 b71 b78
  have b85 : v 85 := u4x3 h.g31.c5140 b2 b71 b78
  have b14 : v 14 := u4x0 h.g46.c8107 b35 b42 b86
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b75 : v 75 := u4x0 (d11719 v h) (neg2 b50) (neg2 b85) b36
  have b62 : ¬ v 62 := u5x2 (d9326 v h) b48 b41 b36 (neg2 b85)
  have b12 : ¬ v 12 := u4x1 h.g0.c20 (neg2 b5) (neg2 b7) (neg2 b14)
  have b79 : ¬ v 79 := u5x0 h.g16.c3171 b30 b55 b62 b35
  exact u4x4 h.g38.c7120 b12 (neg2 b75) b79 b86

theorem d12326 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u9x0 (d12322 v h) b55 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b34 : ¬ v 34 := u9x0 (d12325 v h) b55 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b76 : ¬ v 76 := u5x1 (d12161 v h) b48 b47 b84 b34
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b40 : v 40 := u5x0 (d12194 v h) (neg2 b89) b76 b70 b47
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12327 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : v 55 := u8x0 (d12326 v h) (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 h.g40.c7361 (neg2 b63) b47 b40 (neg2 b89)
  have b33 : v 33 := u4x2 h.g40.c7380 (neg2 b63) b47 b40
  have b75 : ¬ v 75 := u4x2 h.g40.c7371 (neg2 b63) b47 b40
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b34 : ¬ v 34 := u4x3 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b6)
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b84 : v 84 := u5x3 h.g45.c7986 (neg2 b68) b34 (neg2 b76) b48
  have b54 : ¬ v 54 := u4x2 h.g17.c3321 (neg2 b84) b35 b34
  have b61 : v 61 := u9x0 (d12320 v h) b54 (neg2 b6) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b56 : v 56 := u5x2 h.g18.c3469 (neg2 b90) b34 (neg2 b61) b70
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b71 : ¬ v 71 := u4x2 h.g31.c5101 (neg2 b69) b36 b91
  have b2 : v 2 := u4x0 h.g31.c5140 b71 b78 b85
  have b44 : ¬ v 44 := u4x1 h.g1.c116 (neg2 b2) (neg2 b7) (neg2 b49)
  have b37 : ¬ v 37 := u4x1 h.g0.c94 (neg2 b2) (neg2 b6) (neg2 b41)
  exact u4x4 h.g32.c5364 (neg2 b55) b37 b75 b44

theorem d12328 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 76 ∨ ¬ v 71 ∨ ¬ v 34 ∨ v 6 ∨ v 47 ∨ ¬ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b68 : v 68 := u4x2 (d11659 v h) (neg2 b71) b54 b6
  have b61 : v 61 := u5x3 h.g20.c3630 (neg2 b71) b36 b54 b42
  have b41 : v 41 := u5x3 h.g20.c3636 (neg2 b71) b36 b54 b42
  have b62 : ¬ v 62 := u5x3 h.g20.c3633 (neg2 b71) b36 b54 b42
  have b64 : ¬ v 64 := u4x2 (d11611 v h) (neg2 b71) b54 b6
  have b91 : ¬ v 91 := u4x3 h.g48.c8486 (neg2 b61) b35 b42
  have b33 : v 33 := u8x5 (d11969 v h) b62 b47 b64 b35 b48 b6 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b63 : ¬ v 63 := u4x0 h.g40.c7362 b47 b76 b40
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b84 : ¬ v 84 := u4x0 h.g17.c3309 b35 b55 (neg2 b61)
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b2 : ¬ v 2 := u4x0 h.g0.c72 (neg2 b30) (neg2 b5) (neg2 b33)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u5x5 h.g32.c5412 (neg2 b57) b2 b76 b83 b44

theorem d12329 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b6 : ¬ v 6 := u7x0 (d12327 v h) (neg2 b5) (neg2 b7) b78 b35 b48 b36
  have b34 : v 34 := u4x1 h.g42.c7590 b6 b78 b48
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b54 : v 54 := u10x0 (d12328 v h) b76 (neg2 b71) (neg2 b34) b6 b47 (neg2 b5) b35 b48 b36
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b91 : ¬ v 91 := u4x3 h.g47.c8297 (neg2 b54) b35 b42
  have b64 : ¬ v 64 := u4x0 (d11700 v h) (neg2 b71) b36 b91
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b40 : v 40 := u4x1 h.g22.c3945 (neg2 b89) b63 b42
  have b33 : v 33 := u4x1 h.g18.c3459 (neg2 b89) b63 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b50 : v 50 := u4x1 h.g19.c3526 b36 b41 b64
  have b75 : v 75 := u5x2 h.g43.c7686 (neg2 b50) b6 b41 b48
  have b68 : v 68 := u4x1 (d11683 v h) (neg2 b71) (neg2 b50) b6
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b12 : v 12 := u4x1 h.g10.c1675 (neg2 b89) b63 b70
  have b26 : v 26 := u4x1 h.g14.c2971 (neg2 b89) b63 b70
  have b84 : ¬ v 84 := u4x0 h.g17.c3315 b35 (neg2 b54) b62
  have b13 : ¬ v 13 := u4x2 h.g1.c187 (neg2 b12) (neg2 b33) (neg2 b34)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b8 : ¬ v 8 := u4x0 h.g1.c172 (neg2 b29) (neg2 b12) (neg2 b33)
  have b27 : ¬ v 27 := u4x2 h.g3.c334 (neg2 b26) (neg2 b33) (neg2 b34)
  have b28 : ¬ v 28 := u4x3 h.g0.c62 (neg2 b5) (neg2 b26) (neg2 b7)
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b51 : ¬ v 51 := u5x2 h.g9.c1188 (neg2 b71) b8 b13 b14
  have b23 : v 23 := u4x0 h.g12.c2421 b51 b27 b28
  exact u4x4 h.g2.c324 (neg2 b23) (neg2 b30) (neg2 b26) (neg2 b33)

theorem d12330 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 75 ∨ ¬ v 33 ∨ v 76 ∨ ¬ v 71 ∨ v 6 ∨ v 5 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u4x1 (d11668 v h) (neg2 b71) b6 b5
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b64 : ¬ v 64 := u4x0 (d11915 v h) b5 b48 b6
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b83 : ¬ v 83 := u4x0 h.g7.c871 b6 b5 b69
  have b82 : ¬ v 82 := u4x0 h.g6.c844 b5 b6 b69
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b57 : ¬ v 57 := u5x0 h.g39.c7194 b5 b76 b83 b47
  have b50 : ¬ v 50 := u5x0 h.g43.c7680 b6 b75 b82 b48
  exact u4x4 h.g19.c3520 b36 b50 b57 b64

theorem d12331 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 5 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : v 71 := u4x1 h.g42.c7572 b6 b78 b48
  have b76 : ¬ v 76 := u4x1 h.g42.c7581 b6 b78 b48
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b70 : v 70 := u5x4 (d10605 v h) b6 (neg2 b71) b36 b5
  have b33 : v 33 := u4x1 h.g38.c7102 b5 b78 b85
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b91 : v 91 := u9x0 (d12330 v h) b75 (neg2 b33) b76 (neg2 b71) b6 b5 b48 b36
  have b62 : ¬ v 62 := u4x0 h.g49.c8513 b42 b35 (neg2 b91)
  have b55 : ¬ v 55 := u4x0 h.g47.c8324 b42 b35 (neg2 b91)
  have b77 : ¬ v 77 := u4x3 (d9420 v h) b35 (neg2 b91) b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  exact u4x4 h.g45.c8031 (neg2 b70) b48 b77 b84

theorem d12332 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 71 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8297 b35 b42 (neg2 b91)
  have b61 : ¬ v 61 := u4x0 h.g48.c8486 b35 b42 (neg2 b91)
  exact u5x5 h.g20.c3630 (neg2 b71) b36 b54 b61 b42

theorem d12333 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 91 ∨ ¬ v 71 ∨ ¬ v 33 ∨ v 76 ∨ v 5 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b47 : v 47 := u5x4 h.g39.c7200 (neg2 b57) b5 b76 b40
  have b68 : v 68 := u4x2 (d11634 v h) (neg2 b57) (neg2 b71) b5
  have b29 : ¬ v 29 := u4x0 h.g3.c403 (neg2 b43) (neg2 b33) (neg2 b47)
  exact u4x4 h.g31.c5083 (neg2 b68) b29 b36 b91

theorem d12334 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 40 ∨ v 75 ∨ ¬ v 71 ∨ ¬ v 33 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : v 90 := u6x0 (d10495 v h) (neg2 b71) b42 b36 b29 b5
  have b68 : ¬ v 68 := u4x0 h.g31.c5083 b29 b36 b91
  have b61 : v 61 := u4x2 (d11617 v h) (neg2 b71) b68 b5
  have b54 : ¬ v 54 := u4x1 h.g15.c3048 b29 (neg2 b61) b35
  have b50 : v 50 := u4x1 h.g15.c3039 b29 (neg2 b61) b35
  have b41 : v 41 := u5x3 h.g20.c3636 (neg2 b71) b36 b54 b42
  have b62 : ¬ v 62 := u5x3 h.g20.c3633 (neg2 b71) b36 b54 b42
  have b82 : ¬ v 82 := u5x0 h.g6.c829 b5 (neg2 b50) b62 b69
  have b34 : ¬ v 34 := u4x2 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b41)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  exact u4x4 h.g18.c3474 (neg2 b90) b34 b56 b35

theorem d12335 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 33 ∨ v 76 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : ¬ v 85 := u3x1 (d11692 v h) (neg2 b71) b36
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b75 : ¬ v 75 := u4x1 h.g38.c7093 b5 b78 b85
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b64 : ¬ v 64 := u4x0 (d11700 v h) (neg2 b71) b36 b91
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b40 : v 40 := u7x0 (d12333 v h) b91 (neg2 b71) (neg2 b33) b76 b5 b36
  have b29 : v 29 := u9x0 (d12334 v h) (neg2 b40) b75 (neg2 b71) (neg2 b33) b5 b35 b48 b36
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b83 : ¬ v 83 := u4x0 h.g26.c4462 b48 b47 b69
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b57 : ¬ v 57 := u5x0 h.g39.c7194 b5 b76 b83 b47
  have b50 : v 50 := u4x1 h.g19.c3520 b36 b57 b64
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b70 : v 70 := u4x3 h.g8.c1027 (neg2 b89) b5 b63
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  exact u4x4 h.g35.c6454 b4 b32 b78 b85

theorem d12336 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ v 76 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b71 : ¬ v 71 := u8x0 (d12335 v h) (neg2 b33) b76 (neg2 b7) b78 b35 b48 b36
  have b47 : v 47 := u4x3 h.g38.c7086 b5 b71 b78
  have b85 : v 85 := u4x3 h.g38.c7084 b5 b71 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b70 : v 70 := u4x2 (d11554 v h) b63 b5 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3819 (neg2 b85) b36 b63 b42
  exact u4x4 h.g23.c4022 b43 (neg2 b56) b48 (neg2 b70)

theorem d12337 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 85 ∨ v 76 ∨ v 5 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b63 : ¬ v 63 := u4x0 h.g30.c4932 b43 b76 b36
  have b70 : v 70 := u4x2 (d11554 v h) b63 b5 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3819 (neg2 b85) b36 b63 b42
  exact u4x4 h.g23.c4022 b43 (neg2 b56) b48 (neg2 b70)

theorem d12338 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 43 ∨ v 84 ∨ v 54 ∨ v 71 ∨ ¬ v 29 ∨ v 33 ∨ ¬ v 6 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b34 : v 34 := u4x2 h.g45.c8049 (neg2 b70) b48 b84
  have b77 : v 77 := u4x2 h.g45.c8031 (neg2 b70) b48 b84
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u4x4 h.g31.c5142 b2 b71 b78 b44

theorem d12339 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 43 ∨ v 71 ∨ ¬ v 29 ∨ ¬ v 6 ∨ v 78 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  exact u4x4 h.g31.c5142 b2 b71 b78 b44

theorem d12340 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 75 ∨ v 82 ∨ v 84 ∨ ¬ v 50 ∨ v 89 ∨ v 33 ∨ v 5 ∨ ¬ v 7 ∨ ¬ v 49 ∨ v 35 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b61 : ¬ v 61 := u4x2 h.g15.c3084 b30 b33 b35
  have b2 : v 2 := u5x1 h.g32.c5239 (neg2 b50) b30 b82 b89
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b68 : v 68 := u4x3 h.g5.c649 (neg2 b75) b5 b61
  have b44 : ¬ v 44 := u4x1 h.g1.c116 (neg2 b2) (neg2 b7) (neg2 b49)
  exact u5x5 h.g32.c5709 (neg2 b68) b30 b77 b84 b44

theorem d12341 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b6 : v 6 := u6x0 (d12331 v h) b5 b78 b35 b48 b36
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b33 : ¬ v 33 := u7x0 (d12336 v h) b76 (neg2 b7) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b57 : ¬ v 57 := u4x1 (d11636 v h) b76 (neg2 b85) b36
  have b62 : ¬ v 62 := u4x0 h.g29.c4904 b36 b76 (neg2 b85)
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b82 : ¬ v 82 := u5x0 h.g16.c3252 b33 b55 b62 b35
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b43 : v 43 := u6x0 (d12337 v h) (neg2 b85) b76 b5 b48 b36
  have b70 : ¬ v 70 := u12x0 (d12338 v h) (neg2 b43) b84 b54 b71 (neg2 b29) b33 (neg2 b6) b78 b35 b48 b42
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b30 : v 30 := u12x0 (d12340 v h) (neg2 b75) b82 b84 (neg2 b50) b89 b33 b5 (neg2 b7) (neg2 b49) b35 b42
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b34 : ¬ v 34 := u7x1 (d12339 v h) (neg2 b30) (neg2 b43) b71 (neg2 b29) (neg2 b6) b78
  have b83 : v 83 := u4x3 h.g32.c5574 (neg2 b63) b44 b76
  exact u4x4 h.g17.c3285 (neg2 b83) b34 b55 b35

theorem d12342 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 68 ∨ v 55 ∨ v 35 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  exact u4x4 h.g45.c7995 (neg2 b68) b34 b84 b48

theorem d12343 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 63 ∨ v 89 ∨ ¬ v 85 ∨ ¬ v 47 ∨ v 33 ∨ ¬ v 7 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b61 : ¬ v 61 := u4x2 h.g15.c3084 b30 b33 b35
  have b77 : ¬ v 77 := u4x0 h.g21.c3792 b42 b54 b61
  have b69 : ¬ v 69 := u4x0 h.g31.c5093 b36 b77 (neg2 b85)
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b44 : v 44 := u4x1 h.g32.c5592 (neg2 b63) b30 b83
  have b2 : ¬ v 2 := u4x0 h.g1.c116 (neg2 b44) (neg2 b7) (neg2 b49)
  have b37 : ¬ v 37 := u4x0 h.g4.c429 (neg2 b44) (neg2 b40) (neg2 b47)
  exact u5x5 h.g32.c5245 (neg2 b50) b2 b30 b37 b89

theorem d12344 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u6x0 (d12341 v h) (neg2 b7) b78 b35 b48 b36
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b6 : v 6 := u6x0 (d12331 v h) b5 b78 b35 b48 b36
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b47 : v 47 := u4x3 h.g38.c7104 b5 b33 b78
  have b85 : v 85 := u4x3 h.g38.c7102 b5 b33 b78
  have b89 : ¬ v 89 := u4x3 h.g38.c7103 b5 b33 b78
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b57 : ¬ v 57 := u4x0 (d11658 v h) b5 (neg2 b85) b70
  have b63 : v 63 := u4x0 (d11554 v h) b5 b70 (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b75 : v 75 := u4x0 (d11741 v h) (neg2 b50) b89 b36
  have b34 : v 34 := u5x0 (d12342 v h) (neg2 b68) b55 b35 b48
  have b30 : v 30 := u12x0 (d12343 v h) (neg2 b50) (neg2 b40) (neg2 b63) b89 (neg2 b85) (neg2 b47) b33 (neg2 b7) b35 b48 b36
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b86 : ¬ v 86 := u4x3 h.g31.c5141 b2 b71 b78
  have b14 : v 14 := u4x0 h.g46.c8107 b35 b42 b86
  have b12 : ¬ v 12 := u4x0 h.g2.c230 (neg2 b47) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x1 h.g0.c21 (neg2 b6) (neg2 b7) (neg2 b14)
  have b65 : ¬ v 65 := u4x3 h.g9.c1304 (neg2 b75) b12 b13
  have b90 : ¬ v 90 := u4x0 h.g10.c1708 b13 b12 b70
  have b83 : ¬ v 83 := u4x2 h.g42.c7611 b13 (neg2 b76) b48
  have b58 : v 58 := u4x2 h.g4.c460 b2 b5 b65
  exact u5x5 h.g39.c7228 (neg2 b58) b12 (neg2 b75) b83 b90

theorem d12345 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 34 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b33 : v 33 := u6x0 (d12344 v h) (neg2 b7) b78 b35 b48 b36
  have b76 : v 76 := u6x0 (d12341 v h) (neg2 b7) b78 b35 b48 b36
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b6 : v 6 := u6x0 (d12331 v h) b5 b78 b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b41 : v 41 := u4x1 h.g21.c3771 (neg2 b76) b54 b42
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b85 : ¬ v 85 := u4x2 (d11658 v h) (neg2 b57) b5 b70
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b71 : v 71 := u4x1 h.g38.c7084 b5 b78 b85
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b31 : v 31 := u4x1 h.g34.c6373 (neg2 b68) b84 b91
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b72 : ¬ v 72 := u4x1 h.g31.c5155 b2 b37 b85
  have b79 : ¬ v 79 := u5x0 h.g6.c760 b2 b5 (neg2 b57) b69
  have b10 : v 10 := u4x0 h.g33.c5817 b72 b79 b45
  have b12 : v 12 := u4x0 h.g38.c7119 b72 b40 b47
  exact u4x4 h.g1.c181 (neg2 b10) (neg2 b31) (neg2 b12) (neg2 b33)

theorem d12346 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ ¬ v 89 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 76 ∨ v 5 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b41 : v 41 := u4x1 h.g21.c3771 (neg2 b76) b54 b42
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  exact u4x4 h.g19.c3540 b36 b40 b57 b42

theorem d12347 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 54 ∨ ¬ v 34 ∨ ¬ v 33 ∨ ¬ v 76 ∨ ¬ v 6 ∨ ¬ v 7 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b20 : v 20 := u4x0 h.g42.c7641 (neg2 b76) b41 b48
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b19 : ¬ v 19 := u4x0 h.g2.c271 (neg2 b33) (neg2 b20) (neg2 b34)
  exact u4x4 h.g10.c1758 b15 b19 b57 b21

theorem d12348 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u6x0 (d12344 v h) (neg2 b7) b78 b35 b48 b36
  have b76 : v 76 := u6x0 (d12341 v h) (neg2 b7) b78 b35 b48 b36
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b6 : v 6 := u6x0 (d12331 v h) b5 b78 b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b89 : v 89 := u7x0 (d12345 v h) (neg2 b34) (neg2 b7) b78 b35 b48 b36
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b43 : v 43 := u4x1 (d10664 v h) (neg2 b71) b42 b36
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b54 : v 54 := u8x0 (d12346 v h) (neg2 b89) (neg2 b34) (neg2 b33) (neg2 b76) b5 b48 b36
  have b57 : v 57 := u10x0 (d12347 v h) (neg2 b54) (neg2 b34) (neg2 b33) (neg2 b76) (neg2 b6) (neg2 b7) b35 b48 b36
  have b68 : v 68 := u4x2 (d11634 v h) (neg2 b57) (neg2 b71) b5
  have b70 : v 70 := u4x3 h.g8.c1030 (neg2 b89) b5 (neg2 b57)
  have b29 : v 29 := u4x1 h.g31.c5083 (neg2 b68) b36 b91
  have b47 : v 47 := u4x2 h.g25.c4274 (neg2 b76) b48 (neg2 b70)
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12349 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 71 ∨ v 34 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5101 b36 (neg2 b71) b91
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  have b82 : v 82 := u4x2 h.g43.c7806 (neg2 b54) b34 b48
  have b62 : ¬ v 62 := u4x0 h.g29.c4912 b36 (neg2 b71) b90
  exact u4x4 h.g6.c838 (neg2 b82) b5 b62 b69

theorem d12350 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b34 : ¬ v 34 := u6x0 (d12348 v h) (neg2 b7) b78 b35 b48 b36
  have b76 : v 76 := u6x0 (d12341 v h) (neg2 b7) b78 b35 b48 b36
  have b5 : ¬ v 5 := u6x0 (d12329 v h) (neg2 b7) b78 b35 b48 b36
  have b71 : v 71 := u4x1 h.g38.c7085 b5 b78 (neg2 b89)
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  have b64 : ¬ v 64 := u4x0 (d11700 v h) (neg2 b71) b36 b91
  have b54 : ¬ v 54 := u7x0 (d12349 v h) (neg2 b71) b34 b5 b35 b48 b36
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b57 : ¬ v 57 := u4x2 h.g8.c1030 (neg2 b89) b5 b70
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  exact u4x4 h.g19.c3529 b36 (neg2 b55) b57 b64

theorem d12351 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b76 : v 76 := u6x0 (d12341 v h) (neg2 b7) b78 b35 b48 b36
  have b34 : ¬ v 34 := u6x0 (d12348 v h) (neg2 b7) b78 b35 b48 b36
  have b89 : ¬ v 89 := u6x0 (d12350 v h) (neg2 b7) b78 b35 b48 b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  exact u5x5 (d12342 v h) b34 (neg2 b68) b55 b35 b48

theorem d12352 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 34 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u5x0 (d12351 v h) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b50 : ¬ v 50 := u5x0 h.g47.c8188 b7 b35 b42 b89
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b57 : v 57 := u4x2 h.g19.c3522 b36 b50 b42
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  exact u4x4 (d11636 v h) b76 (neg2 b57) (neg2 b85) b36

theorem d12353 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 34 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b7 : ¬ v 7 := u5x0 (d12351 v h) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b89 : v 89 := u6x0 (d12352 v h) b34 b78 b35 b48 b36
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u4x1 (d11636 v h) b76 (neg2 b85) b36
  have b62 : ¬ v 62 := u4x0 h.g29.c4904 b36 b76 (neg2 b85)
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b56 : ¬ v 56 := u4x0 h.g44.c7866 b48 b34 b41
  exact u5x5 h.g21.c3823 (neg2 b85) b36 b56 b41 b70

theorem d12354 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 34 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : ¬ v 54 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u6x0 (d12353 v h) b34 b78 b35 b48 b36
  have b89 : v 89 := u6x0 (d12352 v h) b34 b78 b35 b48 b36
  have b33 : v 33 := u4x1 h.g18.c3465 (neg2 b89) b34 b35
  have b7 : ¬ v 7 := u5x0 (d12351 v h) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : ¬ v 70 := u4x3 h.g25.c4256 (neg2 b76) b48 b54
  have b41 : v 41 := u4x1 h.g21.c3771 (neg2 b76) b54 b42
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b55 : v 55 := u5x2 (d12342 v h) b34 (neg2 b68) b35 b48
  have b57 : v 57 := u4x2 h.g19.c3540 b36 b40 b42
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b47 : v 47 := u6x3 (d12247 v h) b48 (neg2 b85) (neg2 b55) b34 b36
  have b56 : v 56 := u4x1 (d11564 v h) (neg2 b57) (neg2 b85) b70
  have b77 : ¬ v 77 := u4x0 h.g5.c690 b7 b54 (neg2 b57)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b64 : v 64 := u4x3 h.g23.c4018 b43 (neg2 b56) (neg2 b63)
  exact u4x4 (d11595 v h) b91 (neg2 b64) b77 b36

theorem d12355 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b7 : ¬ v 7 := u5x0 (d12351 v h) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b89 : v 89 := u6x0 (d12352 v h) b34 b78 b35 b48 b36
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  have b54 : v 54 := u6x0 (d12354 v h) b34 b78 b35 b48 b36
  have b90 : ¬ v 90 := u4x0 h.g18.c3483 b34 (neg2 b54) b35
  have b41 : v 41 := u4x2 h.g43.c7812 (neg2 b54) b34 b48
  have b57 : ¬ v 57 := u5x0 h.g48.c8377 b7 b35 b42 b90
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  exact u4x4 h.g19.c3540 b36 b40 b57 b42

theorem d12356 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 78 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b34 : v 34 := u5x0 (d12355 v h) b78 b35 b48 b36
  have b7 : ¬ v 7 := u5x0 (d12351 v h) b78 b35 b48 b36
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b89 : v 89 := u5x4 h.g47.c8188 (neg2 b50) b7 b35 b42
  have b63 : v 63 := u4x1 (d11551 v h) (neg2 b50) b7 (neg2 b85)
  have b75 : v 75 := u4x0 (d11719 v h) (neg2 b50) (neg2 b85) b36
  have b5 : v 5 := u4x0 h.g38.c7085 b71 b78 (neg2 b89)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b62 : ¬ v 62 := u5x2 (d9326 v h) b48 b41 b36 (neg2 b85)
  have b56 : v 56 := u5x2 h.g21.c3825 (neg2 b85) b36 b41 b42
  have b77 : ¬ v 77 := u4x0 h.g6.c696 b7 (neg2 b50) b61
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  have b76 : ¬ v 76 := u4x2 h.g44.c7857 (neg2 b56) b48 b41
  have b68 : ¬ v 68 := u5x0 h.g41.c7490 b33 b77 b84 (neg2 b89)
  have b43 : v 43 := u4x1 h.g30.c4932 (neg2 b63) b76 b36
  have b47 : v 47 := u4x1 h.g24.c4240 (neg2 b75) b61 b68
  have b12 : v 12 := u4x1 h.g9.c1297 (neg2 b75) b61 b68
  have b30 : ¬ v 30 := u7x0 (d12339 v h) (neg2 b34) (neg2 b43) b71 (neg2 b29) (neg2 b6) b78
  have b8 : ¬ v 8 := u4x0 h.g1.c214 (neg2 b43) (neg2 b12) (neg2 b47)
  have b58 : v 58 := u4x2 h.g15.c3081 b30 b33 b35
  exact u5x5 h.g29.c4796 (neg2 b58) b8 b76 b36 (neg2 b85)

theorem d12357 (v : Nat → Prop) (h : Inputs v) : v 78 ∨ v 35 ∨ v 36 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : ¬ v 78 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b7 : ¬ v 7 := u5x0 (d12351 v h) b78 b35 b48 b36
  have b91 : ¬ v 91 := u4x3 h.g46.c8075 b7 b35 b78
  have b85 : v 85 := u4x3 h.g46.c8074 b7 b35 b78
  have b71 : ¬ v 71 := u3x0 (d11692 v h) (neg2 b85) b36
  have b6 : v 6 := u4x0 h.g42.c7572 b71 b78 b48
  have b34 : v 34 := u5x0 (d12355 v h) b78 b35 b48 b36
  have b57 : v 57 := u5x0 (d12356 v h) b78 b35 b48 b36
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b56 : v 56 := u4x2 (d11563 v h) (neg2 b57) (neg2 b85) b7
  have b5 : v 5 := u4x1 (d11651 v h) (neg2 b57) b7 (neg2 b85)
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  exact u4x4 h.g41.c7510 (neg2 b68) b33 (neg2 b82) b91

theorem d12358 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 78 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : v 55 := u4x2 (d11581 v h) (neg2 b78) (neg2 b57) b7
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b41 : v 41 := u4x2 h.g19.c3537 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  exact u4x4 h.g21.c3756 (neg2 b75) b40 b61 b42

theorem d12359 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ v 47 ∨ v 33 ∨ ¬ v 57 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b56 : v 56 := u4x1 (d11564 v h) (neg2 b57) (neg2 b85) b70
  exact u4x4 h.g44.c7851 (neg2 b56) b48 (neg2 b76) b82

theorem d12360 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 47 ∨ ¬ v 7 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b40 : v 40 := u4x2 h.g41.c7515 (neg2 b68) b33 b47
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b82 : ¬ v 82 := u4x2 h.g41.c7512 (neg2 b68) b33 b47
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b90 : v 90 := u7x0 (d10172 v h) b48 b42 b41 (neg2 b7) (neg2 b62) (neg2 b6)
  exact u5x5 h.g22.c3957 (neg2 b90) b41 b56 (neg2 b62) b42

theorem d12361 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 90 ∨ v 47 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u4x1 h.g22.c3960 (neg2 b90) b56 b42
  have b40 : ¬ v 40 := u4x1 h.g0.c103 (neg2 b5) (neg2 b6) (neg2 b41)
  have b70 : ¬ v 70 := u4x0 h.g42.c7569 b47 b33 b40
  have b26 : v 26 := u4x0 h.g39.c7191 b33 b40 b47
  have b27 : v 27 := u4x1 h.g15.c2986 (neg2 b90) b56 b70
  exact u4x4 h.g0.c61 (neg2 b5) (neg2 b26) (neg2 b6) (neg2 b27)

theorem d12362 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ ¬ v 56 ∨ v 47 ∨ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3543 b36 b40 b42
  have b61 : ¬ v 61 := u4x0 h.g40.c7326 b33 b40 b47
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  exact u4x4 h.g44.c7842 (neg2 b56) b48 b75 b82

theorem d12363 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b7 : v 7 := u8x0 (d12358 v h) b33 (neg2 b6) (neg2 b5) (neg2 b57) (neg2 b78) b35 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b76 : ¬ v 76 := u9x0 (d12360 v h) b47 (neg2 b7) b33 (neg2 b6) (neg2 b5) b35 b48 b42
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b56 : v 56 := u7x0 (d12361 v h) (neg2 b90) b47 b33 (neg2 b6) (neg2 b5) b42
  have b40 : v 40 := u7x0 (d12362 v h) (neg2 b56) b47 b33 b35 b48 b36
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b50 : v 50 := u4x1 h.g19.c3528 b36 b41 b42
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b69 : v 69 := u4x1 (d11655 v h) (neg2 b57) (neg2 b78) (neg2 b50)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b82 : ¬ v 82 := u5x3 h.g41.c7503 (neg2 b68) b33 (neg2 b75) b47
  have b77 : v 77 := u6x1 (d12317 v h) (neg2 b69) (neg2 b6) b47 (neg2 b5) b48
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b61 : ¬ v 61 := u4x3 h.g17.c3327 (neg2 b84) b35 b33
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b86 : ¬ v 86 := u5x0 h.g7.c940 b2 (neg2 b50) (neg2 b57) b70
  have b65 : v 65 := u4x3 h.g4.c454 b2 (neg2 b50) (neg2 b57)
  have b14 : v 14 := u4x0 h.g46.c8107 b35 b42 b86
  have b12 : v 12 := u4x1 h.g9.c1298 (neg2 b75) b61 (neg2 b65)
  exact u4x4 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7) (neg2 b14)

theorem d12364 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 90 ∨ v 33 ∨ v 47 ∨ v 6 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b50 : ¬ v 50 := u4x2 h.g8.c1051 (neg2 b90) b6 b70
  have b62 : v 62 := u4x3 h.g17.c3324 (neg2 b84) b35 b33
  exact u4x4 h.g19.c3525 b36 b50 (neg2 b62) b42

theorem d12365 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 56 ∨ v 33 ∨ v 47 ∨ v 6 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b75 : ¬ v 75 := u8x0 (d12364 v h) (neg2 b90) b33 b47 b6 b35 b48 b36
  have b83 : ¬ v 83 := u5x3 h.g44.c7844 (neg2 b56) b48 b75 (neg2 b90)
  have b82 : v 82 := u4x3 h.g44.c7842 (neg2 b56) b48 b75
  have b70 : ¬ v 70 := u4x0 h.g42.c7566 b47 b33 (neg2 b82)
  have b62 : v 62 := u4x2 h.g17.c3270 (neg2 b82) b33 b35
  exact u7x7 (d11062 v h) (neg2 b62) b35 b83 b42 b36 b6 b70

theorem d12366 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ v 33 ∨ v 47 ∨ v 6 ∨ ¬ v 57 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b90 : ¬ v 90 := u8x0 (d12365 v h) (neg2 b56) b33 b47 b6 b35 b48 b36
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  exact u4x4 h.g17.c3270 (neg2 b82) b33 b62 b35

theorem d12367 (v : Nat → Prop) (h : Inputs v) : v 90 ∨ v 33 ∨ v 47 ∨ ¬ v 57 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : ¬ v 90 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b68 : v 68 := u4x3 h.g25.c4273 (neg2 b76) b48 b47
  have b84 : ¬ v 84 := u4x0 h.g17.c3324 b35 b33 b62
  exact u4x4 h.g41.c7509 (neg2 b68) b33 b84 b47

theorem d12368 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 47 ∨ v 6 ∨ ¬ v 57 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b56 : ¬ v 56 := u8x0 (d12366 v h) b33 b47 b6 (neg2 b57) b35 b48 b36
  have b90 : v 90 := u7x0 (d12367 v h) b33 b47 (neg2 b57) b35 b48 b36
  have b70 : v 70 := u5x4 h.g8.c1039 (neg2 b90) b6 b56 (neg2 b57)
  have b75 : ¬ v 75 := u8x0 (d12364 v h) (neg2 b90) b33 b47 b6 b35 b48 b36
  have b64 : ¬ v 64 := u5x4 h.g8.c1040 (neg2 b90) b6 b56 (neg2 b57)
  have b82 : ¬ v 82 := u4x3 h.g42.c7566 (neg2 b70) b47 b33
  have b50 : ¬ v 50 := u5x0 h.g43.c7679 b6 b75 b82 (neg2 b90)
  have b62 : v 62 := u8x0 (d11969 v h) b47 b64 b35 b48 b33 b6 b36
  exact u4x4 h.g19.c3525 b36 b50 (neg2 b62) b42

theorem d12369 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 47 ∨ v 6 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b33 : v 33 := u7x0 (d12368 v h) b47 b6 (neg2 b57) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b40 : v 40 := u4x1 h.g19.c3543 b36 (neg2 b62) b42
  have b50 : v 50 := u4x1 h.g19.c3525 b36 (neg2 b62) b42
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b69 : v 69 := u4x1 (d11655 v h) (neg2 b57) (neg2 b78) (neg2 b50)
  have b71 : v 71 := u4x1 h.g42.c7578 b6 b41 b48
  exact u7x7 (d12004 v h) (neg2 b69) (neg2 b71) b41 b48 b47 b35 b36

theorem d12370 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 90 ∨ v 47 ∨ v 6 ∨ v 48 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b70 : v 70 := u4x3 h.g8.c1051 (neg2 b90) b6 (neg2 b50)
  have b75 : ¬ v 75 := u4x0 h.g24.c4247 b47 b48 (neg2 b70)
  have b82 : ¬ v 82 := u4x0 h.g26.c4436 b47 b48 (neg2 b70)
  exact u5x5 h.g43.c7679 (neg2 b50) b6 b75 b82 (neg2 b90)

theorem d12371 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 40 ∨ v 50 ∨ v 47 ∨ ¬ v 7 ∨ ¬ v 57 ∨ ¬ v 49 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u4x0 h.g23.c4031 b47 b48 (neg2 b70)
  have b76 : ¬ v 76 := u4x0 h.g25.c4274 b48 b47 (neg2 b70)
  have b83 : ¬ v 83 := u4x0 h.g26.c4463 b48 b47 (neg2 b70)
  have b46 : v 46 := u4x0 h.g24.c4112 b47 b48 (neg2 b70)
  have b44 : v 44 := u4x0 h.g23.c4058 b47 b48 (neg2 b70)
  have b77 : v 77 := u4x2 h.g41.c7551 (neg2 b70) b47 b40
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b4 : ¬ v 4 := u4x0 h.g1.c123 (neg2 b46) (neg2 b7) (neg2 b49)
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b89 : ¬ v 89 := u4x0 h.g22.c3945 b40 b63 b42
  have b88 : ¬ v 88 := u5x4 h.g36.c6707 (neg2 b57) b4 b76 b83
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b28 : v 28 := u4x0 h.g46.c8161 b35 b42 b88
  have b32 : ¬ v 32 := u4x2 h.g3.c402 (neg2 b29) (neg2 b43) (neg2 b46)
  have b30 : ¬ v 30 := u4x2 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b44)
  have b23 : ¬ v 23 := u4x0 h.g3.c368 (neg2 b44) (neg2 b28) (neg2 b49)
  have b81 : ¬ v 81 := u5x0 h.g16.c3228 b32 b55 (neg2 b61) b35
  exact u4x4 h.g31.c5212 b23 b30 b81 b88

theorem d12372 (v : Nat → Prop) (h : Inputs v) : v 82 ∨ ¬ v 56 ∨ v 70 ∨ v 40 ∨ v 62 ∨ ¬ v 33 ∨ v 47 ∨ v 6 ∨ ¬ v 34 ∨ ¬ v 78 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b82 : ¬ v 82 := fun z => rejected (Or.inl z)
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u4x2 h.g44.c7842 (neg2 b56) b48 b82
  have b76 : ¬ v 76 := u4x2 h.g44.c7851 (neg2 b56) b48 b82
  have b64 : v 64 := u8x3 (d11934 v h) (neg2 b75) b47 (neg2 b78) b40 (neg2 b33) b6 (neg2 b34)
  have b89 : ¬ v 89 := u5x1 (d12194 v h) b40 b76 b70 b47
  have b55 : v 55 := u4x3 (d11569 v h) (neg2 b64) b62 (neg2 b78)
  exact u4x4 h.g47.c8323 (neg2 b55) b42 b35 b89

theorem d12373 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ ¬ v 61 ∨ v 83 ∨ v 75 ∨ ¬ v 69 ∨ v 70 ∨ v 50 ∨ ¬ v 90 ∨ ¬ v 33 ∨ v 47 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 78 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : ¬ v 89 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b29 : v 29 := u4x0 h.g15.c3039 b50 (neg2 b61) b35
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b64 : ¬ v 64 := u4x1 (d11675 v h) (neg2 b78) b55 b6
  have b19 : ¬ v 19 := u14x0 (d11935 v h) b50 (neg2 b7) b70 b75 b47 (neg2 b78) b35 b64 b40 (neg2 b5) (neg2 b33) (neg2 b34) b36
  have b73 : v 73 := u4x1 h.g39.c7146 b19 b40 b47
  have b20 : v 20 := u4x1 h.g12.c2356 (neg2 b90) b19 b70
  have b38 : v 38 := u6x0 (d11938 v h) (neg2 b69) (neg2 b73) b83 b35 b40
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b31 : ¬ v 31 := u4x0 h.g3.c392 (neg2 b38) (neg2 b34) (neg2 b41)
  have b52 : ¬ v 52 := u5x0 h.g28.c4630 b15 b75 (neg2 b78) b89
  exact u4x4 h.g15.c3093 b31 b52 (neg2 b61) b35

theorem d12374 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 68 ∨ v 91 ∨ v 83 ∨ v 75 ∨ ¬ v 69 ∨ v 70 ∨ v 50 ∨ v 62 ∨ ¬ v 33 ∨ v 47 ∨ ¬ v 7 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 78 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b68 : v 68 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b64 : ¬ v 64 := u4x1 (d11675 v h) (neg2 b78) b55 b6
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b19 : ¬ v 19 := u14x0 (d11935 v h) b50 (neg2 b7) b70 b75 b47 (neg2 b78) b35 b64 b40 (neg2 b5) (neg2 b33) (neg2 b34) b36
  have b31 : v 31 := u4x1 h.g34.c6373 (neg2 b68) b84 b91
  have b73 : v 73 := u4x1 h.g39.c7146 b19 b40 b47
  have b38 : ¬ v 38 := u4x1 h.g3.c392 (neg2 b31) (neg2 b34) (neg2 b41)
  exact u6x6 (d11938 v h) b38 (neg2 b69) (neg2 b73) b83 b35 b40

theorem d12375 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ v 85 ∨ v 71 ∨ ¬ v 41 ∨ ¬ v 33 ∨ ¬ v 5 ∨ ¬ v 34 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b2 : ¬ v 2 := u4x0 h.g0.c72 (neg2 b30) (neg2 b5) (neg2 b33)
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  exact u4x4 h.g31.c5146 b2 b71 b37 b85

theorem d12376 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 44 ∨ ¬ v 37 ∨ ¬ v 63 ∨ v 83 ∨ ¬ v 69 ∨ v 40 ∨ v 35 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b83 : ¬ v 83 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : ¬ v 40 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : v 38 := u6x0 (d11938 v h) (neg2 b69) (neg2 b73) b83 b35 b40
  have b45 : v 45 := u4x1 h.g34.c6231 (neg2 b63) (neg2 b73) b83
  exact u4x4 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38) (neg2 b45)

theorem d12377 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u7x0 (d12363 v h) (neg2 b5) (neg2 b57) (neg2 b34) b35 b48 b36
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b62 : ¬ v 62 := u8x0 (d12369 v h) b47 b6 (neg2 b57) (neg2 b34) b35 b48 b36
  have b33 : v 33 := u7x0 (d12368 v h) b47 b6 (neg2 b57) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b50 : ¬ v 50 := u5x0 (d12370 v h) (neg2 b90) b47 b6 b48
  have b41 : v 41 := u4x2 h.g19.c3528 b36 b50 b42
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b70 : ¬ v 70 := u10x0 (d12371 v h) b40 b50 b47 (neg2 b7) (neg2 b57) (neg2 b49) b35 b48 b42
  have b56 : v 56 := u4x2 h.g8.c1042 (neg2 b90) b6 b70
  have b82 : v 82 := u13x0 (d12372 v h) (neg2 b56) b70 b40 b62 (neg2 b33) b47 b6 (neg2 b34) (neg2 b78) b35 b48 b42
  have b69 : v 69 := u4x3 h.g26.c4435 (neg2 b82) b47 b48
  have b75 : ¬ v 75 := u5x2 h.g41.c7530 (neg2 b69) b40 (neg2 b82) b47
  have b77 : v 77 := u5x2 h.g41.c7521 (neg2 b69) b40 (neg2 b82) b47
  have b83 : ¬ v 83 := u5x3 h.g44.c7844 (neg2 b56) b48 b75 (neg2 b90)
  have b71 : ¬ v 71 := u10x4 (d11946 v h) (neg2 b82) b75 b47 (neg2 b90) b35 b40 b48 b6 b36
  have b61 : v 61 := u4x3 h.g21.c3810 (neg2 b77) b42 b40
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b89 : v 89 := u17x0 (d12373 v h) (neg2 b61) b83 b75 (neg2 b69) b70 b50 (neg2 b90) (neg2 b33) b47 (neg2 b7) b6 (neg2 b5) (neg2 b34) (neg2 b78) b35 b36
  have b63 : v 63 := u4x2 h.g22.c3945 (neg2 b89) b40 b42
  have b76 : v 76 := u5x2 (d12194 v h) b40 (neg2 b89) b70 b47
  have b68 : v 68 := u5x4 h.g25.c4270 (neg2 b76) b48 b47 (neg2 b63)
  have b55 : v 55 := u18x0 (d12374 v h) (neg2 b68) b91 b83 b75 (neg2 b69) b70 b50 b62 (neg2 b33) b47 (neg2 b7) b6 (neg2 b5) (neg2 b34) (neg2 b78) b35 b36
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b30 : ¬ v 30 := u7x0 (d12375 v h) b85 b71 (neg2 b41) (neg2 b33) (neg2 b5) (neg2 b34)
  have b37 : v 37 := u4x2 h.g32.c5731 (neg2 b68) b30 b91
  have b44 : v 44 := u4x3 h.g32.c5538 (neg2 b61) b30 b83
  have b73 : ¬ v 73 := u8x0 (d12376 v h) (neg2 b44) (neg2 b37) (neg2 b63) b83 (neg2 b69) b40 b35
  have b54 : ¬ v 54 := u4x1 h.g15.c3074 b30 (neg2 b61) (neg2 b68)
  have b19 : v 19 := u4x0 h.g39.c7146 b73 b40 b47
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  exact u14x14 (d11935 v h) (neg2 b19) b50 (neg2 b7) b70 b75 b47 (neg2 b78) b35 b64 b40 (neg2 b5) (neg2 b33) (neg2 b34) b36

theorem d12378 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b6 : ¬ v 6 := u7x0 (d12363 v h) (neg2 b5) (neg2 b57) (neg2 b34) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b33 : v 33 := u7x0 (d12368 v h) b47 b6 (neg2 b57) b35 b48 b36
  have b62 : ¬ v 62 := u8x0 (d12369 v h) b47 b6 (neg2 b57) (neg2 b34) b35 b48 b36
  have b90 : ¬ v 90 := u8x0 (d12377 v h) (neg2 b7) (neg2 b5) (neg2 b57) (neg2 b34) b35 b48 b36
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b71 : ¬ v 71 := u4x1 (d11629 v h) (neg2 b57) b90 b36
  have b61 : ¬ v 61 := u4x0 h.g48.c8485 b35 b42 b90
  have b70 : ¬ v 70 := u4x3 h.g25.c4274 (neg2 b76) b48 b47
  have b83 : ¬ v 83 := u4x2 h.g42.c7584 b6 (neg2 b76) b48
  have b41 : v 41 := u4x2 h.g42.c7587 b6 (neg2 b76) b48
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b77 : ¬ v 77 := u4x0 h.g21.c3810 b42 b40 b61
  have b75 : ¬ v 75 := u4x0 h.g21.c3756 b40 b61 b42
  have b69 : ¬ v 69 := u4x0 h.g41.c7524 b40 b77 b47
  have b55 : v 55 := u4x1 (d11570 v h) b62 b69 (neg2 b78)
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b85 : ¬ v 85 := u4x3 h.g28.c4715 (neg2 b55) b36 b75
  have b63 : v 63 := u5x3 h.g22.c3934 (neg2 b89) b40 (neg2 b55) b70
  have b30 : ¬ v 30 := u7x0 (d12375 v h) b85 b71 (neg2 b41) (neg2 b33) (neg2 b5) (neg2 b34)
  have b2 : v 2 := u5x1 h.g32.c5428 (neg2 b57) b30 b83 b90
  have b44 : v 44 := u4x1 h.g32.c5592 (neg2 b63) b30 b83
  exact u4x4 h.g1.c116 (neg2 b2) (neg2 b44) (neg2 b7) (neg2 b49)

theorem d12379 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b6 : ¬ v 6 := u7x0 (d12363 v h) (neg2 b5) (neg2 b57) (neg2 b34) b35 b48 b36
  have b7 : ¬ v 7 := u7x0 (d12378 v h) (neg2 b5) (neg2 b57) (neg2 b34) b35 b48 b36
  have b55 : v 55 := u4x2 (d11581 v h) (neg2 b78) (neg2 b57) b7
  have b50 : ¬ v 50 := u4x0 (d11582 v h) (neg2 b57) b7 (neg2 b78)
  have b91 : ¬ v 91 := u4x3 h.g46.c8081 b7 b35 b42
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b62 : ¬ v 62 := u4x2 h.g19.c3534 b36 (neg2 b55) b42
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b56 : v 56 := u4x2 (d11563 v h) (neg2 b57) (neg2 b85) b7
  have b75 : v 75 := u4x2 h.g28.c4715 (neg2 b55) b36 (neg2 b85)
  have b54 : v 54 := u4x2 h.g5.c666 (neg2 b76) b6 b7
  have b68 : v 68 := u4x3 h.g25.c4264 (neg2 b76) b48 (neg2 b56)
  have b82 : v 82 := u4x3 h.g44.c7851 (neg2 b56) b48 (neg2 b76)
  have b84 : ¬ v 84 := u4x0 h.g17.c3315 b35 (neg2 b54) b62
  have b33 : v 33 := u4x1 h.g41.c7510 (neg2 b68) (neg2 b82) b91
  have b19 : v 19 := u4x0 h.g39.c7151 (neg2 b75) (neg2 b82) (neg2 b89)
  have b26 : v 26 := u4x0 h.g39.c7178 (neg2 b75) (neg2 b82) (neg2 b89)
  have b64 : ¬ v 64 := u5x0 h.g44.c7878 b6 (neg2 b76) b84 b48
  exact u6x6 (d10989 v h) (neg2 b33) (neg2 b26) (neg2 b19) b50 b64 (neg2 b34)

theorem d12380 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 75 ∨ ¬ v 33 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : v 70 := u4x3 h.g8.c1030 (neg2 b89) b5 (neg2 b57)
  have b40 : v 40 := u4x2 h.g38.c7100 b5 (neg2 b75) (neg2 b89)
  have b83 : v 83 := u5x3 h.g39.c7202 (neg2 b57) b5 (neg2 b75) (neg2 b89)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b55 : v 55 := u4x2 h.g26.c4445 (neg2 b83) b48 (neg2 b70)
  exact u4x4 h.g19.c3537 b36 (neg2 b55) b41 b42

theorem d12381 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 54 ∨ ¬ v 69 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : v 77 := u4x2 h.g45.c8010 (neg2 b69) b41 b48
  exact u4x4 h.g21.c3798 (neg2 b77) b42 b54 b41

theorem d12382 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b5 : ¬ v 5 := u6x0 (d12379 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b89 : ¬ v 89 := u8x0 (d12380 v h) (neg2 b75) (neg2 b33) b5 (neg2 b57) (neg2 b34) b48 b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b41 : v 41 := u5x0 (d12381 v h) b54 (neg2 b69) b48 b42
  have b40 : ¬ v 40 := u4x1 h.g3.c397 (neg2 b33) (neg2 b34) (neg2 b41)
  have b61 : v 61 := u4x2 h.g21.c3756 (neg2 b75) b40 b42
  have b91 : v 91 := u4x3 h.g41.c7531 (neg2 b69) b40 (neg2 b75)
  exact u4x4 h.g48.c8486 (neg2 b61) b35 b42 (neg2 b91)

theorem d12383 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 69 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b91 : ¬ v 91 := u4x0 (d12332 v h) (neg2 b71) b35 b36
  exact u4x4 h.g31.c5101 (neg2 b69) b36 (neg2 b71) b91

theorem d12384 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 75 ∨ ¬ v 33 ∨ v 71 ∨ v 64 ∨ v 5 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : ¬ v 40 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b89 : ¬ v 89 := u4x3 h.g38.c7091 b5 b71 b40
  have b85 : v 85 := u4x3 h.g38.c7090 b5 b71 b40
  have b47 : v 47 := u4x3 h.g38.c7092 b5 b71 b40
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b29 : v 29 := u3x0 (d10810 v h) (neg2 b85) b36
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  exact u4x4 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33) (neg2 b47)

theorem d12385 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b5 : ¬ v 5 := u6x0 (d12379 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b64 : ¬ v 64 := u4x0 (d11740 v h) (neg2 b57) (neg2 b78) b5
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b75 : ¬ v 75 := u7x0 (d12382 v h) (neg2 b33) (neg2 b57) (neg2 b34) b35 b48 b36
  have b40 : v 40 := u8x0 (d12384 v h) b75 (neg2 b33) b71 b64 b5 b48 b36
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3960 b41 b56 b42
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d12386 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 75 ∨ ¬ v 69 ∨ ¬ v 57 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b76 : ¬ v 76 := u4x2 h.g45.c8019 (neg2 b69) b41 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3960 b41 b56 b42
  exact u4x4 (d11643 v h) b76 (neg2 b57) b36 b90

theorem d12387 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ v 33 ∨ v 5 ∨ ¬ v 57 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b83 : v 83 := u5x3 h.g39.c7211 (neg2 b57) b5 b33 (neg2 b89)
  have b70 : v 70 := u4x3 h.g8.c1030 (neg2 b89) b5 (neg2 b57)
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b55 : v 55 := u5x2 h.g26.c4442 (neg2 b83) b48 (neg2 b63) (neg2 b70)
  have b77 : v 77 := u4x2 h.g45.c8034 (neg2 b70) b48 (neg2 b83)
  exact u4x4 h.g21.c3801 (neg2 b77) b42 (neg2 b55) b61

theorem d12388 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 56 ∨ ¬ v 90 ∨ v 84 ∨ ¬ v 7 ∨ ¬ v 69 ∨ v 5 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b56 : ¬ v 56 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b70 : ¬ v 70 := u5x0 h.g45.c8030 b48 b77 b84 (neg2 b90)
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b6 : v 6 := u4x1 h.g8.c1060 (neg2 b90) b5 b70
  have b20 : v 20 := u4x1 h.g12.c2338 (neg2 b90) b56 b70
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d12389 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 75 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u6x0 (d12379 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b33 : ¬ v 33 := u6x0 (d12385 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b89 : ¬ v 89 := u7x0 (d12387 v h) b33 b5 (neg2 b57) b35 b48 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b29 : v 29 := u5x1 h.g16.c3162 (neg2 b78) b33 b62 b35
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b41 : v 41 := u6x0 (d12386 v h) b75 (neg2 b69) (neg2 b57) b48 b36
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b7 : v 7 := u4x3 (d11652 v h) (neg2 b57) (neg2 b78) b5
  have b85 : ¬ v 85 := u4x2 (d11636 v h) b76 (neg2 b57) b36
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b43 : v 43 := u4x2 (d11640 v h) (neg2 b57) b76 b36
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  have b77 : v 77 := u10x0 (d12388 v h) b56 (neg2 b90) b84 (neg2 b7) (neg2 b69) b5 b35 b48 b36
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30)
  have b38 : ¬ v 38 := u4x1 h.g3.c392 (neg2 b31) (neg2 b34) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  exact u7x7 (d9411 v h) b71 b44 b37 b45 b38 (neg2 b30) (neg2 b31)

theorem d12390 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u6x0 (d12379 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b33 : ¬ v 33 := u6x0 (d12385 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b89 : ¬ v 89 := u7x0 (d12387 v h) b33 b5 (neg2 b57) b35 b48 b42
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b64 : ¬ v 64 := u4x0 (d11740 v h) (neg2 b57) (neg2 b78) b5
  have b7 : v 7 := u4x3 (d11652 v h) (neg2 b57) (neg2 b78) b5
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b50 : ¬ v 50 := u4x1 (d11741 v h) b75 b89 b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3525 b36 b50 b42
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b76 : v 76 := u7x0 (d12389 v h) b75 (neg2 b57) (neg2 b34) b35 b48 b36
  have b43 : v 43 := u4x0 h.g23.c4012 b50 b48 b64
  have b82 : ¬ v 82 := u4x0 h.g17.c3270 b33 b62 b35
  have b56 : ¬ v 56 := u4x0 h.g44.c7851 b48 (neg2 b76) b82
  have b68 : v 68 := u4x3 h.g25.c4255 (neg2 b76) b48 b54
  have b47 : v 47 := u4x3 h.g41.c7509 (neg2 b68) b33 b84
  have b91 : v 91 := u4x3 h.g41.c7507 (neg2 b68) b33 b84
  have b77 : ¬ v 77 := u4x3 (d9420 v h) b35 (neg2 b91) b42
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b90 : ¬ v 90 := u10x2 (d12388 v h) b77 b56 b84 (neg2 b7) (neg2 b69) b5 b35 b48 b36
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b83 : v 83 := u5x3 h.g39.c7210 (neg2 b57) b5 b33 b90
  have b20 : v 20 := u4x2 h.g10.c1762 b15 b19 b64
  have b6 : v 6 := u4x0 h.g42.c7575 b71 (neg2 b83) b48
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d12391 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 75 ∨ v 55 ∨ v 33 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 78 ∨ ¬ v 49 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b68 : v 68 := u4x3 h.g5.c652 (neg2 b75) b5 (neg2 b57)
  have b64 : ¬ v 64 := u4x0 (d11740 v h) (neg2 b57) (neg2 b78) b5
  have b7 : v 7 := u4x3 (d11652 v h) (neg2 b57) (neg2 b78) b5
  have b69 : v 69 := u4x1 (d11656 v h) (neg2 b57) b5 (neg2 b78)
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b62 : ¬ v 62 := u4x0 h.g49.c8513 b42 b35 (neg2 b91)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b28 : v 28 := u4x0 h.g46.c8162 b35 b42 (neg2 b91)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b47 : v 47 := u5x4 h.g41.c7500 (neg2 b68) b33 (neg2 b75) b84
  have b66 : ¬ v 66 := u5x4 h.g11.c2009 (neg2 b78) b15 b55 b62
  have b19 : ¬ v 19 := u4x0 h.g2.c314 (neg2 b47) (neg2 b21) (neg2 b49)
  have b26 : ¬ v 26 := u4x0 h.g3.c377 (neg2 b47) (neg2 b28) (neg2 b49)
  have b3 : v 3 := u4x0 h.g4.c490 b5 (neg2 b57) b66
  have b59 : ¬ v 59 := u4x2 h.g10.c1759 b15 b19 b64
  have b24 : v 24 := u4x0 h.g12.c2458 b26 b59 b66
  exact u4x4 h.g0.c57 (neg2 b3) (neg2 b24) (neg2 b7) (neg2 b28)

theorem d12392 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b5 : ¬ v 5 := u6x0 (d12379 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b33 : ¬ v 33 := u6x0 (d12385 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b89 : ¬ v 89 := u7x0 (d12387 v h) b33 b5 (neg2 b57) b35 b48 b42
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b55 : ¬ v 55 := u4x0 h.g47.c8323 b42 b35 b89
  have b75 : v 75 := u6x0 (d12390 v h) (neg2 b57) (neg2 b34) b35 b48 b36
  have b68 : v 68 := u4x3 h.g5.c652 (neg2 b75) b5 (neg2 b57)
  have b77 : v 77 := u10x0 (d12391 v h) (neg2 b75) b55 b33 b5 (neg2 b57) (neg2 b78) (neg2 b49) b35 b36
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b84 : ¬ v 84 := u4x0 h.g17.c3327 b35 b33 (neg2 b61)
  exact u4x4 h.g41.c7507 (neg2 b68) b33 b84 b91

theorem d12393 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 84 ∨ ¬ v 75 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b68 : ¬ v 68 := u5x0 h.g41.c7498 b33 (neg2 b75) b84 b91
  have b6 : v 6 := u4x2 h.g5.c655 (neg2 b75) b5 b68
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b89 : ¬ v 89 := u4x0 h.g18.c3462 b33 (neg2 b61) b35
  have b30 : v 30 := u4x0 h.g15.c3084 b33 (neg2 b61) b35
  have b54 : ¬ v 54 := u4x0 h.g47.c8296 b35 b42 b89
  have b71 : ¬ v 71 := u4x0 (d11733 v h) (neg2 b50) b89 (neg2 b78)
  have b2 : ¬ v 2 := u4x0 h.g0.c73 (neg2 b30) (neg2 b6) (neg2 b34)
  have b41 : v 41 := u4x3 h.g21.c3798 (neg2 b77) b42 b54
  have b76 : ¬ v 76 := u4x0 h.g25.c4255 b48 b54 b68
  have b37 : ¬ v 37 := u4x1 h.g3.c388 (neg2 b30) (neg2 b34) (neg2 b41)
  have b85 : v 85 := u4x3 h.g31.c5146 b2 b71 b37
  have b44 : v 44 := u4x3 h.g31.c5148 b2 b71 b37
  have b43 : v 43 := u6x0 (d12337 v h) (neg2 b85) b76 b5 b48 b36
  exact u4x4 h.g3.c400 (neg2 b29) (neg2 b43) (neg2 b30) (neg2 b44)

theorem d12394 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ ¬ v 29 ∨ v 41 ∨ ¬ v 33 ∨ v 64 ∨ ¬ v 75 ∨ v 5 ∨ v 57 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b68 : ¬ v 68 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b90 : v 90 := u4x3 h.g48.c8485 (neg2 b61) b35 b42
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  exact u4x4 h.g23.c4015 b43 (neg2 b56) b57 b64

theorem d12395 (v : Nat → Prop) (h : Inputs v) : v 84 ∨ ¬ v 75 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : ¬ v 84 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b64 : ¬ v 64 := u5x0 h.g40.c7390 b5 (neg2 b75) b84 b91
  have b33 : v 33 := u9x0 (d12393 v h) b84 (neg2 b75) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b54 : v 54 := u4x2 h.g21.c3798 (neg2 b77) b42 b41
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b68 : v 68 := u11x0 (d12394 v h) (neg2 b29) b41 (neg2 b33) b64 (neg2 b75) b5 b57 b35 b48 b42
  have b30 : v 30 := u4x1 h.g32.c5725 (neg2 b68) b84 b91
  have b31 : v 31 := u4x1 h.g34.c6373 (neg2 b68) b84 b91
  have b37 : ¬ v 37 := u4x1 h.g3.c387 (neg2 b30) (neg2 b33) (neg2 b40)
  have b38 : ¬ v 38 := u4x1 h.g3.c391 (neg2 b31) (neg2 b33) (neg2 b40)
  have b51 : v 51 := u4x1 h.g19.c3555 b37 b41 b42
  have b52 : v 52 := u4x1 h.g19.c3582 b38 b41 b42
  have b8 : v 8 := u4x0 h.g8.c1099 (neg2 b51) b57 b64
  have b15 : v 15 := u4x0 h.g10.c1747 (neg2 b52) b57 b64
  have b12 : ¬ v 12 := u4x2 h.g1.c172 (neg2 b8) (neg2 b29) (neg2 b33)
  have b13 : ¬ v 13 := u4x2 h.g1.c173 (neg2 b8) (neg2 b29) (neg2 b34)
  have b10 : ¬ v 10 := u4x2 h.g1.c170 (neg2 b8) (neg2 b29) (neg2 b31)
  have b19 : ¬ v 19 := u4x2 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b33)
  have b66 : v 66 := u4x3 h.g8.c1141 b10 b12 b13
  exact u5x5 h.g41.c7444 (neg2 b66) b19 (neg2 b75) b84 b91

theorem d12396 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 6 ∨ v 70 ∨ ¬ v 89 ∨ ¬ v 7 ∨ v 61 ∨ ¬ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u4x2 h.g12.c2329 (neg2 b89) b19 b70
  have b21 : v 21 := u4x1 h.g11.c2001 (neg2 b77) b19 b61
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d12397 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 75 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b84 : v 84 := u8x0 (d12395 v h) (neg2 b75) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b82 : ¬ v 82 := u4x2 h.g38.c7097 b5 (neg2 b75) (neg2 b89)
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b64 : ¬ v 64 := u4x3 h.g5.c650 (neg2 b75) b5 b61
  have b68 : v 68 := u4x3 h.g5.c649 (neg2 b75) b5 b61
  have b7 : v 7 := u4x1 h.g6.c705 (neg2 b77) b5 b61
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b56 : v 56 := u5x2 h.g22.c3957 (neg2 b90) b41 (neg2 b62) b42
  have b43 : v 43 := u4x0 h.g23.c4021 (neg2 b56) b48 b64
  have b47 : ¬ v 47 := u4x3 h.g3.c403 (neg2 b29) (neg2 b43) (neg2 b33)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b6 : v 6 := u5x3 (d12370 v h) (neg2 b50) (neg2 b90) b47 b48
  have b63 : v 63 := u4x2 h.g8.c1027 (neg2 b89) b5 b70
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b83 : v 83 := u6x0 (d11995 v h) (neg2 b63) (neg2 b90) b41 b48 b47
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b37 : v 37 := u4x2 h.g31.c5146 b2 b71 b85
  have b79 : ¬ v 79 := u4x2 h.g31.c5143 b2 b71 b85
  have b30 : ¬ v 30 := u4x0 h.g3.c387 (neg2 b37) (neg2 b33) (neg2 b40)
  have b12 : v 12 := u4x0 h.g38.c7121 (neg2 b75) b79 (neg2 b89)
  have b58 : v 58 := u4x2 h.g15.c3071 b30 (neg2 b54) (neg2 b68)
  have b14 : v 14 := u4x1 h.g9.c1527 (neg2 b84) b55 (neg2 b58)
  have b19 : v 19 := u7x0 (d12396 v h) (neg2 b6) b70 (neg2 b89) (neg2 b7) b61 (neg2 b77)
  have b20 : ¬ v 20 := u4x2 h.g2.c271 (neg2 b19) (neg2 b33) (neg2 b34)
  have b21 : ¬ v 21 := u4x3 h.g1.c146 (neg2 b12) (neg2 b19) (neg2 b14)
  exact u4x4 h.g11.c2178 (neg2 b84) b21 b55 b20

theorem d12398 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 26 ∨ v 2 ∨ ¬ v 83 ∨ v 47 ∨ ¬ v 19 ∨ v 82 ∨ v 61 ∨ ¬ v 62 ∨ ¬ v 77 ∨ v 57 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b87 : v 87 := u4x3 h.g46.c8134 b21 b35 b42
  have b20 : v 20 := u4x1 h.g11.c2151 (neg2 b83) b55 b21
  have b52 : ¬ v 52 := u4x2 h.g11.c1992 (neg2 b77) b21 b61
  have b31 : v 31 := u4x1 h.g33.c5996 (neg2 b54) b82 (neg2 b87)
  have b41 : ¬ v 41 := u4x3 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b20)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20)
  have b38 : v 38 := u4x0 h.g19.c3582 b52 b41 b42
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b56 : v 56 := u5x2 h.g22.c3957 (neg2 b90) b41 (neg2 b62) b42
  have b67 : ¬ v 67 := u4x3 h.g14.c2798 (neg2 b83) b27 b55
  have b74 : v 74 := u4x1 h.g42.c7656 b27 (neg2 b83) b48
  have b37 : v 37 := u4x2 h.g31.c5146 b2 b71 b85
  have b46 : v 46 := u4x0 h.g24.c4111 b47 b48 b67
  have b39 : v 39 := u4x1 h.g38.c7045 (neg2 b69) (neg2 b74) b91
  have b30 : ¬ v 30 := u4x0 h.g3.c385 (neg2 b37) (neg2 b31) (neg2 b38)
  have b44 : ¬ v 44 := u4x1 h.g4.c428 (neg2 b37) (neg2 b39) (neg2 b46)
  exact u4x4 h.g32.c5403 (neg2 b56) b44 b30 b82

theorem d12399 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ ¬ v 19 ∨ ¬ v 63 ∨ v 33 ∨ v 82 ∨ v 64 ∨ ¬ v 7 ∨ v 61 ∨ ¬ v 62 ∨ ¬ v 75 ∨ ¬ v 77 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b83 : v 83 := u5x3 h.g40.c7373 (neg2 b63) b47 b33 (neg2 b89)
  have b6 : v 6 := u8x4 (d12364 v h) (neg2 b75) (neg2 b90) b33 b47 b35 b48 b36
  have b43 : v 43 := u4x0 h.g23.c4030 b47 b48 b64
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b69 : v 69 := u4x3 h.g26.c4462 (neg2 b83) b48 b47
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b26 : v 26 := u7x0 (d11976 v h) b57 (neg2 b29) (neg2 b89) b70 b64 b33
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b21 : v 21 := u14x0 (d12398 v h) (neg2 b26) b2 (neg2 b83) b47 (neg2 b19) b82 b61 (neg2 b62) (neg2 b77) b57 b35 b48 b36
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b28 : ¬ v 28 := u4x3 h.g2.c251 (neg2 b19) (neg2 b26) (neg2 b21)
  have b66 : ¬ v 66 := u5x4 h.g11.c2015 (neg2 b78) b15 b55 b20
  have b76 : ¬ v 76 := u4x1 h.g42.c7638 b20 (neg2 b83) b48
  have b73 : v 73 := u4x1 h.g42.c7629 b20 (neg2 b83) b48
  have b88 : v 88 := u4x3 h.g46.c8161 b28 b35 b42
  have b45 : v 45 := u4x0 h.g23.c4084 b47 b48 b66
  have b85 : ¬ v 85 := u4x3 h.g29.c4904 (neg2 b62) b36 b76
  have b32 : v 32 := u4x1 h.g35.c6644 (neg2 b54) b82 (neg2 b88)
  have b39 : v 39 := u4x1 h.g37.c6848 (neg2 b62) b76 (neg2 b88)
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b37 : v 37 := u4x2 h.g31.c5146 b2 b71 b85
  have b80 : ¬ v 80 := u4x2 h.g33.c5800 b3 (neg2 b73) b85
  have b87 : ¬ v 87 := u5x4 h.g33.c5879 (neg2 b50) b3 (neg2 b73) b82
  have b30 : ¬ v 30 := u4x0 h.g3.c386 (neg2 b37) (neg2 b32) (neg2 b39)
  have b16 : ¬ v 16 := u4x0 h.g2.c282 (neg2 b37) (neg2 b19) (neg2 b40)
  exact u4x4 h.g31.c5185 b16 b30 b80 b87

theorem d12400 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 63 ∨ v 33 ∨ v 82 ∨ v 64 ∨ ¬ v 7 ∨ ¬ v 84 ∨ ¬ v 75 ∨ ¬ v 77 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : v 47 := u15x0 (d12399 v h) (neg2 b19) (neg2 b63) b33 b82 b64 (neg2 b7) b61 (neg2 b62) (neg2 b75) (neg2 b77) (neg2 b34) b35 b48 b36
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b20 : v 20 := u4x3 h.g11.c2178 (neg2 b84) b21 b55
  have b52 : ¬ v 52 := u4x2 h.g11.c1992 (neg2 b77) b21 b61
  have b41 : ¬ v 41 := u4x3 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b20)
  have b38 : v 38 := u4x0 h.g19.c3579 b52 (neg2 b62) b42
  have b56 : v 56 := u5x2 h.g22.c3957 (neg2 b90) b41 (neg2 b62) b42
  have b45 : ¬ v 45 := u4x1 h.g4.c433 (neg2 b38) (neg2 b40) (neg2 b47)
  have b76 : ¬ v 76 := u4x2 h.g44.c7851 (neg2 b56) b48 b82
  have b70 : ¬ v 70 := u4x3 h.g23.c4067 b45 b52 b48
  have b83 : v 83 := u4x3 h.g34.c6222 (neg2 b63) b45 b76
  have b26 : v 26 := u7x0 (d11976 v h) b57 (neg2 b29) (neg2 b89) b70 b64 b33
  have b28 : ¬ v 28 := u4x2 h.g3.c377 (neg2 b26) (neg2 b47) (neg2 b49)
  have b27 : ¬ v 27 := u4x3 h.g2.c250 (neg2 b19) (neg2 b26) (neg2 b20)
  exact u4x4 h.g14.c2799 (neg2 b83) b27 b55 b28

theorem d12401 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b84 : v 84 := u8x0 (d12395 v h) (neg2 b75) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b7 : v 7 := u4x1 h.g6.c705 (neg2 b77) b5 b61
  have b68 : v 68 := u4x3 h.g5.c649 (neg2 b75) b5 b61
  have b64 : ¬ v 64 := u4x3 h.g5.c650 (neg2 b75) b5 b61
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b82 : ¬ v 82 := u4x2 h.g38.c7097 b5 (neg2 b75) (neg2 b89)
  have b33 : ¬ v 33 := u8x0 (d12397 v h) (neg2 b75) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b63 : v 63 := u5x3 h.g18.c3449 (neg2 b89) b33 (neg2 b54) (neg2 b68)
  have b19 : ¬ v 19 := u13x0 (d12400 v h) (neg2 b63) b33 b82 b64 (neg2 b7) (neg2 b84) (neg2 b75) (neg2 b77) (neg2 b34) b35 b48 b36
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  have b21 : v 21 := u4x1 h.g11.c2001 (neg2 b77) b19 b61
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  have b43 : ¬ v 43 := u4x1 h.g2.c300 (neg2 b15) (neg2 b21) (neg2 b49)
  have b70 : v 70 := u4x3 h.g12.c2356 (neg2 b90) b20 b19
  exact u5x5 h.g25.c4310 (neg2 b78) b43 b55 b48 (neg2 b70)

theorem d12402 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 61 ∨ ¬ v 62 ∨ ¬ v 7 ∨ v 75 ∨ v 91 ∨ ¬ v 77 ∨ v 5 ∨ v 57 ∨ ¬ v 34 ∨ ¬ v 49 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b21 : v 21 := u4x1 h.g11.c2001 (neg2 b77) b19 b61
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b64 : v 64 := u4x3 h.g10.c1756 b15 b19 b57
  have b66 : ¬ v 66 := u4x3 h.g10.c1757 b15 b19 b57
  have b6 : v 6 := u4x3 (d11915 v h) (neg2 b64) b5 b48
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b52 : ¬ v 52 := u5x0 h.g43.c7734 b20 b75 b82 b48
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b38 : v 38 := u4x0 h.g19.c3579 b52 (neg2 b62) b42
  have b45 : v 45 := u4x0 h.g23.c4066 b52 b48 b66
  have b44 : v 44 := u5x4 h.g32.c5223 (neg2 b50) b2 b75 b82
  have b37 : v 37 := u4x2 h.g31.c5146 b2 b71 b85
  exact u4x4 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38) (neg2 b45)

theorem d12403 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 19 ∨ ¬ v 54 ∨ ¬ v 90 ∨ v 75 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  have b6 : v 6 := u5x3 (d12370 v h) (neg2 b50) (neg2 b90) b47 b48
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b69 : v 69 := u5x4 h.g11.c2014 (neg2 b78) b15 b55 b20
  have b66 : ¬ v 66 := u5x4 h.g11.c2015 (neg2 b78) b15 b55 b20
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b45 : v 45 := u4x0 h.g23.c4084 b47 b48 b66
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b38 : v 38 := u4x2 h.g33.c5794 b3 b71 b85
  have b44 : v 44 := u5x4 h.g32.c5223 (neg2 b50) b2 b75 b82
  have b37 : v 37 := u4x2 h.g31.c5146 b2 b71 b85
  exact u4x4 h.g4.c427 (neg2 b37) (neg2 b44) (neg2 b38) (neg2 b45)

theorem d12404 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b75 : ¬ v 75 := u7x0 (d12401 v h) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b19 : v 19 := u13x0 (d12402 v h) b61 (neg2 b62) (neg2 b7) b75 b91 (neg2 b77) b5 b57 (neg2 b34) (neg2 b49) b48 b36
  have b21 : ¬ v 21 := u10x0 (d12403 v h) (neg2 b19) (neg2 b54) (neg2 b90) b75 b5 (neg2 b34) b35 b48 b36
  have b20 : v 20 := u4x3 h.g11.c2178 (neg2 b84) b21 b55
  have b41 : ¬ v 41 := u4x3 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b20)
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  exact u5x5 h.g22.c3957 (neg2 b90) b41 b56 (neg2 b62) b42

theorem d12405 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 21 ∨ ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 7 ∨ v 75 ∨ v 55 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 78 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b20)
  have b62 : v 62 := u5x3 h.g11.c2010 (neg2 b78) b15 b55 b21
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b6 : v 6 := u5x1 h.g43.c7686 (neg2 b50) b75 b41 b48
  have b90 : v 90 := u7x0 (d10172 v h) b48 b42 b41 (neg2 b7) (neg2 b62) (neg2 b6)
  exact u5x5 h.g22.c3957 (neg2 b90) b41 b56 (neg2 b62) b42

theorem d12406 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 89 ∨ v 75 ∨ v 55 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 78 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b20 : ¬ v 20 := u13x0 (d12405 v h) b21 (neg2 b19) (neg2 b29) (neg2 b7) b75 b55 (neg2 b50) (neg2 b40) (neg2 b34) (neg2 b78) b48 b42
  have b83 : ¬ v 83 := u4x0 h.g11.c2151 b20 b55 b21
  have b15 : v 15 := u5x1 h.g11.c2016 (neg2 b78) b55 b20 b21
  have b33 : ¬ v 33 := u4x3 h.g2.c256 (neg2 b15) (neg2 b29) (neg2 b19)
  have b47 : ¬ v 47 := u4x3 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b19)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  exact u5x5 h.g40.c7373 (neg2 b63) b47 b33 b83 (neg2 b89)

theorem d12407 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 54 ∨ v 75 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b21 : v 21 := u15x0 (d12406 v h) (neg2 b19) (neg2 b29) (neg2 b7) (neg2 b43) (neg2 b89) b75 b55 (neg2 b50) (neg2 b40) (neg2 b34) (neg2 b78) b35 b48 b42
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  have b90 : ¬ v 90 := u10x3 (d12403 v h) (neg2 b21) (neg2 b19) (neg2 b54) b75 b5 (neg2 b34) b35 b48 b36
  have b62 : ¬ v 62 := u4x0 h.g49.c8512 b42 b35 b90
  have b69 : v 69 := u4x2 (d11574 v h) b62 (neg2 b78) (neg2 b50)
  have b66 : ¬ v 66 := u5x4 h.g11.c2009 (neg2 b78) b15 b55 b62
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b45 : v 45 := u4x0 h.g23.c4084 b47 b48 b66
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b3 : ¬ v 3 := u4x0 h.g1.c120 (neg2 b45) (neg2 b7) (neg2 b49)
  have b6 : v 6 := u5x1 h.g43.c7680 (neg2 b50) b75 b82 b48
  have b87 : ¬ v 87 := u5x4 h.g33.c5870 (neg2 b50) b3 b75 b82
  have b80 : ¬ v 80 := u4x2 h.g33.c5791 b3 b71 b85
  have b59 : v 59 := u4x2 h.g4.c478 b3 (neg2 b50) b66
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  have b76 : ¬ v 76 := u4x1 h.g42.c7633 b20 b80 b87
  exact u5x5 h.g29.c4819 (neg2 b59) b15 b76 (neg2 b78) b90

theorem d12408 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 84 ∨ v 85 ∨ v 75 ∨ v 91 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 78 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : ¬ v 84 := fun z => rejected (Or.inr (Or.inl z))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b62 : v 62 := u4x1 (d11737 v h) (neg2 b64) b5 (neg2 b78)
  have b71 : ¬ v 71 := u4x1 (d11700 v h) (neg2 b64) b36 b91
  have b33 : v 33 := u5x2 h.g40.c7399 (neg2 b64) b5 b84 b91
  have b90 : v 90 := u4x3 h.g48.c8503 (neg2 b62) b42 (neg2 b77)
  have b82 : ¬ v 82 := u4x2 h.g38.c7087 b5 b71 b85
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b56 : ¬ v 56 := u4x0 h.g44.c7842 b48 b75 b82
  exact u5x5 h.g22.c3957 (neg2 b90) b41 b56 (neg2 b62) b42

theorem d12409 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b91 : ¬ v 91 := u4x1 (d9420 v h) b35 b42 (neg2 b77)
  have b75 : ¬ v 75 := u7x0 (d12401 v h) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b84 : ¬ v 84 := u7x0 (d12404 v h) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b64 : ¬ v 64 := u12x0 (d12408 v h) b84 b85 b75 b91 (neg2 b77) b5 (neg2 b40) (neg2 b34) (neg2 b78) b48 b36
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b29 : v 29 := u4x0 h.g15.c3045 (neg2 b54) b57 b35
  have b19 : ¬ v 19 := u8x0 (d12407 v h) (neg2 b54) b75 b5 (neg2 b34) b35 b48 b36
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  exact u4x4 h.g11.c2007 (neg2 b77) b21 b19 b20

theorem d12410 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b75 : ¬ v 75 := u7x0 (d12401 v h) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b54 : ¬ v 54 := u7x0 (d12409 v h) (neg2 b77) b5 (neg2 b34) b35 b48 b36
  have b41 : v 41 := u4x3 h.g21.c3798 (neg2 b77) b42 b54
  have b61 : v 61 := u4x3 h.g21.c3792 (neg2 b77) b42 b54
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  exact u4x4 h.g18.c3462 (neg2 b89) b33 (neg2 b61) b35

theorem d12411 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 71 ∨ ¬ v 6 ∨ ¬ v 63 ∨ ¬ v 7 ∨ v 85 ∨ ¬ v 34 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b3 : v 3 := u4x0 h.g33.c5791 b71 (neg2 b80) b85
  have b45 : ¬ v 45 := u4x1 h.g1.c120 (neg2 b3) (neg2 b7) (neg2 b49)
  have b31 : ¬ v 31 := u4x1 h.g0.c77 (neg2 b3) (neg2 b6) (neg2 b34)
  exact u4x4 h.g34.c6243 (neg2 b63) b45 b31 (neg2 b80)

theorem d12412 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 15 ∨ ¬ v 21 ∨ v 80 ∨ v 33 ∨ v 54 ∨ ¬ v 7 ∨ ¬ v 89 ∨ v 77 ∨ v 55 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b19 : v 19 := u4x0 h.g39.c7157 b33 b80 (neg2 b89)
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b66 : ¬ v 66 := u5x4 h.g11.c2015 (neg2 b78) b15 b55 b20
  have b69 : v 69 := u5x4 h.g11.c2014 (neg2 b78) b15 b55 b20
  have b73 : v 73 := u4x1 h.g42.c7626 b20 b80 b48
  have b45 : v 45 := u4x0 h.g23.c4084 b47 b48 b66
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b68 : v 68 := u7x6 (d9184 v h) (neg2 b7) (neg2 b45) (neg2 b21) (neg2 b73) (neg2 b49) b54
  have b62 : ¬ v 62 := u4x0 h.g49.c8513 b42 b35 (neg2 b91)
  have b84 : v 84 := u5x3 h.g41.c7490 (neg2 b68) b33 b77 (neg2 b89)
  exact u4x4 h.g17.c3306 (neg2 b84) b35 b55 b62

theorem d12413 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 54 ∨ v 75 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b77 : ¬ v 77 := u6x0 (d12410 v h) b5 (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b6 : v 6 := u5x1 h.g43.c7680 (neg2 b50) b75 b82 b48
  have b71 : ¬ v 71 := u5x0 h.g20.c3630 b36 b54 b61 b42
  have b80 : ¬ v 80 := u8x0 (d12411 v h) b71 (neg2 b6) (neg2 b63) (neg2 b7) b85 (neg2 b34) (neg2 b49)
  have b19 : v 19 := u4x0 h.g39.c7157 b33 b80 (neg2 b89)
  have b21 : v 21 := u15x0 (d12406 v h) (neg2 b19) (neg2 b29) (neg2 b7) (neg2 b43) (neg2 b89) b75 b55 (neg2 b50) (neg2 b40) (neg2 b34) (neg2 b78) b35 b48 b42
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : v 20 := u13x0 (d12412 v h) b15 (neg2 b21) b80 b33 b54 (neg2 b7) (neg2 b89) b77 b55 b35 b48 b36
  exact u4x4 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7) (neg2 b21)

theorem d12414 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 75 ∨ v 77 ∨ v 55 ∨ ¬ v 78 ∨ v 35 ∨ v 48 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b56 : ¬ v 56 := u4x0 h.g44.c7848 b48 b75 b41
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b90 : ¬ v 90 := u4x0 h.g22.c3960 b41 b56 b42
  have b62 : v 62 := u4x0 (d11570 v h) b55 b69 (neg2 b78)
  exact u4x4 h.g49.c8512 (neg2 b62) b42 b35 b90

theorem d12415 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u6x0 (d12410 v h) b5 (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b85 : ¬ v 85 := u4x2 (d11719 v h) b75 (neg2 b50) b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b41 : v 41 := u8x0 (d12414 v h) b75 b77 b55 (neg2 b78) b35 b48 b42
  have b33 : ¬ v 33 := u4x0 h.g3.c397 (neg2 b40) (neg2 b34) (neg2 b41)
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b82 : ¬ v 82 := u4x2 h.g38.c7105 b5 b33 b85
  have b54 : v 54 := u8x1 (d12413 v h) b33 b75 b5 (neg2 b34) b35 b48 b36
  have b6 : v 6 := u5x1 h.g43.c7680 (neg2 b50) b75 b82 b48
  have b2 : ¬ v 2 := u7x0 (d12324 v h) b82 (neg2 b34) (neg2 b54) (neg2 b6) (neg2 b7) (neg2 b49)
  have b19 : ¬ v 19 := u8x0 (d12407 v h) (neg2 b54) b75 b5 (neg2 b34) b35 b48 b36
  have b86 : ¬ v 86 := u5x4 h.g32.c5222 (neg2 b50) b2 b75 b82
  have b80 : v 80 := u4x2 h.g39.c7157 b19 b33 (neg2 b89)
  have b14 : v 14 := u4x0 h.g46.c8107 b35 b42 b86
  have b71 : v 71 := u8x1 (d12411 v h) (neg2 b80) (neg2 b6) (neg2 b63) (neg2 b7) b85 (neg2 b34) (neg2 b49)
  have b8 : ¬ v 8 := u4x0 h.g1.c216 (neg2 b43) (neg2 b14) (neg2 b49)
  exact u4x4 h.g27.c4504 b8 (neg2 b71) (neg2 b78) b86

theorem d12416 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 43 ∨ v 64 ∨ v 61 ∨ ¬ v 75 ∨ v 57 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u4x3 h.g11.c1947 (neg2 b75) b19 b61
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d12420 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 19 ∨ v 33 ∨ ¬ v 75 ∨ v 77 ∨ v 5 ∨ v 55 ∨ ¬ v 49 ∨ v 35 ∨ v 42 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b62 : ¬ v 62 := u4x0 h.g49.c8513 b42 b35 (neg2 b91)
  have b61 : ¬ v 61 := u4x0 h.g48.c8486 b35 b42 (neg2 b91)
  have b21 : v 21 := u4x0 h.g46.c8135 b35 b42 (neg2 b91)
  have b84 : ¬ v 84 := u4x0 h.g17.c3306 b35 b55 b62
  have b68 : v 68 := u4x3 h.g5.c649 (neg2 b75) b5 b61
  have b47 : ¬ v 47 := u4x1 h.g2.c314 (neg2 b19) (neg2 b21) (neg2 b49)
  exact u5x5 h.g41.c7491 (neg2 b68) b33 b77 b84 b47

theorem d12422 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 75 ∨ v 77 ∨ v 5 ∨ v 57 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b20 : ¬ v 20 := u4x2 h.g2.c292 (neg2 b19) (neg2 b40) (neg2 b41)
  have b91 : ¬ v 91 := u10x0 (d12420 v h) (neg2 b19) b33 (neg2 b75) b77 b5 b55 (neg2 b49) b35 b42
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b15 : v 15 := u5x1 h.g11.c2014 (neg2 b78) b55 b20 b69
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b47 : ¬ v 47 := u4x3 h.g2.c298 (neg2 b15) (neg2 b43) (neg2 b19)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b84 : ¬ v 84 := u4x0 h.g11.c2178 b21 b55 b20
  exact u4x4 h.g41.c7507 (neg2 b68) b33 b84 b91

theorem d12423 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 19 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b75 : v 75 := u6x0 (d12415 v h) b5 (neg2 b34) b35 b48 b36
  have b77 : ¬ v 77 := u6x0 (d12410 v h) b5 (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b62 : v 62 := u4x0 (d11570 v h) b55 b69 (neg2 b78)
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b64 : ¬ v 64 := u4x1 (d11595 v h) b91 b77 b36
  have b15 : v 15 := u4x0 h.g10.c1756 b19 b57 b64
  have b20 : ¬ v 20 := u4x2 h.g2.c257 (neg2 b15) (neg2 b29) (neg2 b34)
  have b21 : ¬ v 21 := u4x2 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b49)
  exact u4x4 h.g11.c1953 (neg2 b75) b19 b20 b21

theorem d12424 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 29 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b75 : v 75 := u6x0 (d12415 v h) b5 (neg2 b34) b35 b48 b36
  have b77 : ¬ v 77 := u6x0 (d12410 v h) b5 (neg2 b34) b35 b48 b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b69 : v 69 := u8x0 (d12423 v h) b19 (neg2 b29) b5 (neg2 b34) b35 b48 b36
  have b91 : v 91 := u4x3 h.g31.c5092 (neg2 b69) b36 b77
  have b43 : v 43 := u4x3 h.g31.c5094 (neg2 b69) b36 b77
  have b62 : ¬ v 62 := u4x0 h.g49.c8513 b42 b35 (neg2 b91)
  have b61 : ¬ v 61 := u4x0 h.g48.c8486 b35 b42 (neg2 b91)
  have b64 : ¬ v 64 := u4x0 (d11737 v h) b62 b5 (neg2 b78)
  exact u7x7 (d12416 v h) b19 (neg2 b43) b64 b61 (neg2 b75) b57 (neg2 b49)

theorem d12425 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 84 ∨ ¬ v 43 ∨ v 69 ∨ v 55 ∨ ¬ v 78 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b55 : ¬ v 55 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b15 : v 15 := u5x1 h.g11.c2014 (neg2 b78) b55 b20 b69
  have b21 : v 21 := u4x1 h.g11.c2178 (neg2 b84) b55 b20
  exact u4x4 h.g2.c300 (neg2 b15) (neg2 b43) (neg2 b21) (neg2 b49)

theorem d12426 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 6 ∨ v 91 ∨ v 33 ∨ v 77 ∨ v 57 ∨ ¬ v 34 ∨ ¬ v 78 ∨ ¬ v 49 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b20 : v 20 := u7x0 (d12425 v h) (neg2 b84) (neg2 b43) b69 b55 (neg2 b78) (neg2 b49)
  have b21 : ¬ v 21 := u4x3 h.g0.c42 (neg2 b6) (neg2 b20) (neg2 b7)
  have b15 : ¬ v 15 := u4x0 h.g2.c257 (neg2 b29) (neg2 b20) (neg2 b34)
  have b59 : ¬ v 59 := u4x3 h.g11.c2175 (neg2 b84) b21 b55
  have b66 : ¬ v 66 := u5x0 h.g30.c5011 b15 b77 b36 b91
  have b52 : ¬ v 52 := u4x1 h.g10.c1749 b15 b57 b21
  have b31 : v 31 := u4x0 h.g15.c3108 b33 b59 b35
  have b45 : v 45 := u4x0 h.g23.c4060 b52 b59 b66
  exact u4x4 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31) (neg2 b45)

theorem d12427 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u6x0 (d12415 v h) b5 (neg2 b34) b35 b48 b36
  have b77 : ¬ v 77 := u6x0 (d12410 v h) b5 (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b19 : v 19 := u7x0 (d12424 v h) (neg2 b29) b5 (neg2 b34) b35 b48 b36
  have b91 : ¬ v 91 := u10x0 (d12420 v h) (neg2 b19) b33 (neg2 b75) b77 b5 b55 (neg2 b49) b35 b42
  have b41 : ¬ v 41 := u10x1 (d12422 v h) (neg2 b19) b33 (neg2 b75) b77 b5 b57 b35 b48 b36
  have b69 : ¬ v 69 := u4x0 h.g31.c5092 b36 b77 b91
  have b62 : v 62 := u4x0 (d11570 v h) b55 b69 (neg2 b78)
  have b6 : v 6 := u4x3 (d11665 v h) b69 (neg2 b78) b5
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b84 : ¬ v 84 := u13x0 (d12426 v h) (neg2 b7) (neg2 b43) (neg2 b6) b91 b33 b77 b57 (neg2 b34) (neg2 b78) (neg2 b49) b35 b36
  have b68 : ¬ v 68 := u4x0 h.g41.c7507 b33 b84 b91
  have b61 : v 61 := u4x2 h.g5.c649 (neg2 b75) b5 b68
  have b47 : v 47 := u4x1 h.g24.c4246 (neg2 b75) b48 b68
  have b89 : ¬ v 89 := u4x0 h.g18.c3462 b33 (neg2 b61) b35
  have b31 : v 31 := u4x0 h.g15.c3111 b33 (neg2 b61) b35
  have b21 : ¬ v 21 := u4x2 h.g2.c314 (neg2 b19) (neg2 b47) (neg2 b49)
  have b15 : ¬ v 15 := u4x0 h.g2.c298 (neg2 b43) (neg2 b19) (neg2 b47)
  have b52 : ¬ v 52 := u5x0 h.g47.c8242 b21 b35 b42 b89
  have b45 : ¬ v 45 := u4x3 h.g3.c401 (neg2 b29) (neg2 b43) (neg2 b31)
  have b66 : ¬ v 66 := u5x0 h.g30.c5005 b15 b77 b84 b91
  exact u4x4 h.g23.c4066 b45 b52 b48 b66

theorem d12428 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ v 82 ∨ ¬ v 7 ∨ v 76 ∨ ¬ v 56 ∨ ¬ v 62 ∨ ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 40 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b38 : v 38 := u4x1 h.g34.c6200 (neg2 b62) b76 (neg2 b87)
  have b31 : ¬ v 31 := u4x0 h.g3.c391 (neg2 b38) (neg2 b33) (neg2 b40)
  have b45 : v 45 := u4x1 h.g33.c6051 (neg2 b56) b31 b82
  have b3 : v 3 := u5x1 h.g33.c5888 (neg2 b50) b31 b82 (neg2 b87)
  exact u4x4 h.g1.c120 (neg2 b3) (neg2 b45) (neg2 b7) (neg2 b49)

theorem d12429 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b77 : ¬ v 77 := u6x0 (d12410 v h) b5 (neg2 b34) b35 b48 b36
  have b75 : v 75 := u6x0 (d12415 v h) b5 (neg2 b34) b35 b48 b36
  have b33 : v 33 := u6x0 (d12427 v h) b5 (neg2 b34) b35 b48 b36
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  have b69 : ¬ v 69 := u4x0 h.g45.c8010 b41 b77 b48
  have b70 : ¬ v 70 := u4x0 h.g45.c8037 b48 b77 b41
  have b62 : v 62 := u4x0 (d11570 v h) b55 b69 (neg2 b78)
  have b6 : v 6 := u4x3 (d11665 v h) b69 (neg2 b78) b5
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b56 : v 56 := u5x2 h.g22.c3955 (neg2 b90) b41 (neg2 b62) b70
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b76 : ¬ v 76 := u5x2 h.g44.c7856 (neg2 b56) b48 b41 (neg2 b90)
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b82 : ¬ v 82 := u4x2 h.g38.c7096 b5 (neg2 b75) b85
  have b87 : ¬ v 87 := u10x0 (d12428 v h) b82 (neg2 b7) b76 (neg2 b56) (neg2 b62) (neg2 b33) (neg2 b50) (neg2 b40) (neg2 b49)
  have b21 : v 21 := u4x0 h.g46.c8134 b35 b42 b87
  have b15 : ¬ v 15 := u4x0 h.g2.c300 (neg2 b43) (neg2 b21) (neg2 b49)
  have b20 : ¬ v 20 := u4x1 h.g0.c42 (neg2 b6) (neg2 b7) (neg2 b21)
  exact u5x5 h.g11.c2014 (neg2 b78) b15 b55 b20 b69

theorem d12430 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d12429 v h) (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b62 : v 62 := u4x0 (d11570 v h) b55 b69 (neg2 b78)
  have b83 : ¬ v 83 := u4x0 h.g26.c4444 b48 b55 b69
  have b43 : v 43 := u5x1 h.g25.c4309 (neg2 b78) b55 b48 b69
  have b6 : v 6 := u4x2 (d11666 v h) b69 (neg2 b78) (neg2 b50)
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b33 : ¬ v 33 := u4x1 h.g0.c82 (neg2 b5) (neg2 b6) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6)
  have b56 : v 56 := u4x2 h.g22.c3960 (neg2 b90) b41 b42
  have b85 : ¬ v 85 := u5x4 (d9326 v h) b48 b41 (neg2 b62) b36
  have b75 : v 75 := u4x2 h.g44.c7848 (neg2 b56) b48 b41
  have b7 : v 7 := u4x0 h.g46.c8080 b35 b42 b85
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b77 : ¬ v 77 := u7x1 (d11076 v h) b33 b35 b83 b42 b47 b70
  have b84 : v 84 := u4x2 h.g41.c7507 (neg2 b68) b33 b91
  exact u13x13 (d12426 v h) (neg2 b84) (neg2 b7) (neg2 b43) (neg2 b6) b91 b33 b77 b57 (neg2 b34) (neg2 b78) (neg2 b49) b35 b36

theorem d12431 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 75 ∨ v 33 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b69 : v 69 := u5x0 (d12430 v h) (neg2 b34) b35 b48 b36
  have b5 : v 5 := u5x0 (d12429 v h) (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g24.c4247 (neg2 b75) b47 b48
  have b68 : v 68 := u4x3 h.g24.c4246 (neg2 b75) b47 b48
  have b84 : v 84 := u4x2 h.g41.c7509 (neg2 b68) b33 b47
  have b62 : v 62 := u4x3 h.g17.c3306 (neg2 b84) b35 b55
  have b61 : ¬ v 61 := u4x3 h.g17.c3309 (neg2 b84) b35 b55
  have b90 : v 90 := u4x3 h.g49.c8512 (neg2 b62) b42 b35
  have b91 : ¬ v 91 := u4x3 h.g49.c8513 (neg2 b62) b42 b35
  have b6 : v 6 := u5x3 (d12370 v h) (neg2 b50) (neg2 b90) b47 b48
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b54 : v 54 := u4x2 h.g21.c3795 (neg2 b77) b42 (neg2 b62)
  have b89 : v 89 := u4x3 h.g47.c8296 (neg2 b54) b35 b42
  have b19 : v 19 := u7x0 (d12396 v h) (neg2 b6) b70 (neg2 b89) (neg2 b7) b61 (neg2 b77)
  have b20 : ¬ v 20 := u4x3 h.g0.c40 (neg2 b5) (neg2 b19) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u4x4 h.g11.c2178 (neg2 b84) b21 b55 b20

theorem d12432 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d12429 v h) (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b6 : v 6 := u4x2 (d11587 v h) b55 (neg2 b78) b7
  have b62 : v 62 := u4x1 (d11586 v h) (neg2 b50) (neg2 b78) b7
  have b41 : v 41 := u5x1 (d9326 v h) b48 (neg2 b62) b36 (neg2 b85)
  exact u4x4 h.g0.c103 (neg2 b5) (neg2 b40) (neg2 b6) (neg2 b41)

theorem d12433 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b5 : v 5 := u5x0 (d12429 v h) (neg2 b34) b35 b48 b36
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b7 : v 7 := u5x0 (d12432 v h) (neg2 b34) b35 b48 b36
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b69 : v 69 := u5x0 (d12430 v h) (neg2 b34) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b29 : v 29 := u4x0 h.g15.c3054 b33 b57 b35
  have b75 : ¬ v 75 := u7x1 (d12431 v h) (neg2 b7) b33 (neg2 b34) b35 b48 b36
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b43 : v 43 := u4x2 (d11722 v h) (neg2 b50) b75 b36
  have b63 : v 63 := u4x2 h.g18.c3459 (neg2 b89) b33 b35
  have b61 : ¬ v 61 := u4x2 h.g18.c3462 (neg2 b89) b33 b35
  have b82 : ¬ v 82 := u5x3 h.g40.c7376 (neg2 b63) b47 b33 (neg2 b89)
  have b83 : v 83 := u4x3 h.g40.c7374 (neg2 b63) b47 b33
  have b6 : v 6 := u5x1 h.g43.c7680 (neg2 b50) b75 b82 b48
  have b70 : ¬ v 70 := u4x3 h.g26.c4463 (neg2 b83) b48 b47
  have b77 : v 77 := u6x1 (d12317 v h) (neg2 b69) (neg2 b6) b47 (neg2 b5) b48
  have b19 : v 19 := u7x0 (d12396 v h) (neg2 b6) b70 (neg2 b89) (neg2 b7) b61 (neg2 b77)
  have b21 : ¬ v 21 := u4x3 h.g0.c41 (neg2 b5) (neg2 b19) (neg2 b7)
  exact u15x15 (d12406 v h) b21 (neg2 b19) (neg2 b29) (neg2 b7) (neg2 b43) (neg2 b89) b75 b55 (neg2 b50) (neg2 b40) (neg2 b34) (neg2 b78) b35 b48 b42

theorem d12434 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : ¬ v 57 := u5x0 (d12392 v h) (neg2 b34) b35 b48 b36
  have b40 : v 40 := u4x1 h.g19.c3540 b36 b57 b42
  have b5 : v 5 := u5x0 (d12429 v h) (neg2 b34) b35 b48 b36
  have b69 : v 69 := u5x0 (d12430 v h) (neg2 b34) b35 b48 b36
  have b71 : ¬ v 71 := u4x0 (d12383 v h) (neg2 b69) b35 b36
  have b33 : v 33 := u5x0 (d12433 v h) (neg2 b34) b35 b48 b36
  have b6 : ¬ v 6 := u4x2 h.g0.c82 (neg2 b5) (neg2 b33) (neg2 b34)
  have b41 : ¬ v 41 := u4x3 h.g3.c397 (neg2 b33) (neg2 b40) (neg2 b34)
  exact u4x4 h.g42.c7578 b6 b71 b41 b48

theorem d12435 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ ¬ v 40 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b57 : ¬ v 57 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b41 : v 41 := u4x2 h.g42.c7596 b6 b34 b48
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b50 : v 50 := u4x1 h.g19.c3522 b36 b57 b42
  have b55 : ¬ v 55 := u4x1 h.g19.c3531 b36 b57 b42
  have b7 : v 7 := u4x3 (d11674 v h) (neg2 b50) (neg2 b78) b6
  have b82 : v 82 := u5x3 h.g43.c7698 (neg2 b50) b6 b34 b48
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x3 h.g26.c4436 (neg2 b82) b47 b48
  have b75 : ¬ v 75 := u4x0 h.g24.c4246 b47 b48 b68
  have b76 : ¬ v 76 := u4x0 h.g5.c673 b6 (neg2 b50) b68
  have b89 : v 89 := u4x2 (d11741 v h) b75 (neg2 b50) b36
  have b63 : ¬ v 63 := u4x0 h.g40.c7356 b47 b76 b83
  have b12 : v 12 := u4x1 h.g10.c1675 (neg2 b89) b63 b70
  have b13 : ¬ v 13 := u4x2 h.g1.c208 (neg2 b12) (neg2 b40) (neg2 b41)
  have b14 : ¬ v 14 := u4x3 h.g0.c20 (neg2 b5) (neg2 b12) (neg2 b7)
  have b8 : ¬ v 8 := u4x0 h.g1.c172 (neg2 b29) (neg2 b12) (neg2 b33)
  exact u5x5 h.g9.c1368 (neg2 b78) b8 b55 b13 b14

theorem d12436 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ ¬ v 40 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b57 : v 57 := u8x0 (d12435 v h) (neg2 b40) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b41 : v 41 := u4x2 h.g42.c7596 b6 b34 b48
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b7 : v 7 := u4x3 (d11581 v h) (neg2 b78) (neg2 b57) b55
  have b84 : ¬ v 84 := u4x0 h.g17.c3312 b35 b55 b34
  have b68 : ¬ v 68 := u5x1 (d12342 v h) b34 b55 b35 b48
  have b29 : v 29 := u5x1 h.g16.c3150 (neg2 b78) b55 b34 b35
  have b64 : ¬ v 64 := u4x0 (d11650 v h) (neg2 b57) (neg2 b78) b55
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b70 : ¬ v 70 := u4x0 h.g45.c8049 b48 b34 b84
  have b76 : ¬ v 76 := u4x0 h.g25.c4273 b48 b47 b68
  have b62 : ¬ v 62 := u7x0 (d11062 v h) b35 b83 b42 b36 b6 b70
  have b90 : v 90 := u4x3 (d11643 v h) b76 (neg2 b57) b36
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b50 : ¬ v 50 := u5x2 h.g8.c1048 (neg2 b90) b6 (neg2 b57) b70
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b26 : ¬ v 26 := u7x0 (d11068 v h) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)
  have b67 : ¬ v 67 := u4x3 h.g14.c2783 (neg2 b82) b26 b62
  have b74 : v 74 := u4x1 h.g39.c7170 b26 (neg2 b82) b47
  have b46 : v 46 := u4x0 h.g24.c4111 b47 b48 b67
  have b4 : v 4 := u5x1 h.g5.c610 (neg2 b74) b54 b6 b68
  exact u4x4 h.g1.c123 (neg2 b4) (neg2 b46) (neg2 b7) (neg2 b49)

theorem d12437 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 40 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b55 : v 55 := u8x0 (d12436 v h) (neg2 b40) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b89 : v 89 := u4x3 h.g47.c8323 (neg2 b55) b42 b35
  have b62 : ¬ v 62 := u4x2 h.g19.c3534 b36 (neg2 b55) b42
  have b91 : ¬ v 91 := u4x3 h.g47.c8324 (neg2 b55) b42 b35
  have b57 : v 57 := u8x0 (d12435 v h) (neg2 b40) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b83 : ¬ v 83 := u4x2 h.g42.c7593 b6 b34 b48
  have b41 : v 41 := u4x2 h.g42.c7596 b6 b34 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b77 : v 77 := u4x2 h.g31.c5092 (neg2 b69) b36 b91
  have b29 : v 29 := u4x2 h.g31.c5110 (neg2 b69) b36 b91
  have b90 : v 90 := u5x2 (d9045 v h) b42 b35 (neg2 b77) (neg2 b55)
  have b56 : v 56 := u4x2 h.g18.c3474 (neg2 b90) b34 b35
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  have b82 : v 82 := u4x3 h.g44.c7860 (neg2 b56) b48 b34
  have b7 : v 7 := u4x1 h.g5.c690 (neg2 b77) b54 (neg2 b57)
  have b21 : v 21 := u9x0 (d11064 v h) b54 (neg2 b77) (neg2 b33) (neg2 b55) b35 b83 (neg2 b40) b42
  have b47 : ¬ v 47 := u4x1 h.g1.c125 (neg2 b5) (neg2 b7) (neg2 b49)
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b50 : ¬ v 50 := u5x0 (d12370 v h) (neg2 b90) b47 b6 b48
  have b70 : ¬ v 70 := u4x3 h.g26.c4436 (neg2 b82) b47 b48
  have b63 : v 63 := u4x2 h.g12.c2323 (neg2 b89) b19 b70
  have b20 : v 20 := u4x2 h.g12.c2329 (neg2 b89) b19 b70
  have b76 : v 76 := u4x2 h.g40.c7356 (neg2 b63) b47 b83
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b26 : ¬ v 26 := u7x0 (d11068 v h) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  exact u4x4 h.g2.c252 (neg2 b20) (neg2 b27) (neg2 b21) (neg2 b28)

theorem d12438 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 69 ∨ v 62 ∨ ¬ v 57 ∨ ¬ v 40 ∨ v 6 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b47 : ¬ v 47 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b50 : ¬ v 50 := u4x3 (d11574 v h) b62 (neg2 b78) b69
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b41 : v 41 := u4x2 h.g42.c7596 b6 b34 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b82 : ¬ v 82 := u4x0 h.g26.c4435 b47 b48 b69
  have b43 : v 43 := u5x1 h.g25.c4327 (neg2 b78) b47 b48 b69
  have b56 : ¬ v 56 := u4x0 h.g44.c7860 b48 b34 b82
  have b54 : ¬ v 54 := u4x0 h.g43.c7806 b34 b82 b48
  have b90 : ¬ v 90 := u4x0 h.g18.c3474 b34 b56 b35
  have b76 : v 76 := u4x0 (d11643 v h) (neg2 b57) b36 b90
  have b64 : ¬ v 64 := u4x3 h.g5.c665 (neg2 b76) b6 b54
  have b84 : v 84 := u5x3 (d12161 v h) b48 (neg2 b76) b47 b34
  have b26 : ¬ v 26 := u7x0 (d11068 v h) b50 b64 (neg2 b33) (neg2 b29) (neg2 b41) (neg2 b40)
  have b28 : v 28 := u4x1 h.g14.c2838 (neg2 b84) b26 b62
  have b22 : v 22 := u5x1 h.g13.c2674 (neg2 b78) b26 b62 b69
  exact u4x4 h.g3.c363 (neg2 b22) (neg2 b43) (neg2 b28) (neg2 b49)

theorem d12439 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 33 ∨ v 35 ∨ v 48 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b34 : ¬ v 34 := u4x0 (d12434 v h) b35 b48 b36
  have b78 : v 78 := u4x0 (d12357 v h) b35 b36 b48
  have b49 : v 49 := u4x0 (d12314 v h) b35 b48 b36
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b57 : v 57 := u8x0 (d12435 v h) (neg2 b40) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b55 : v 55 := u8x0 (d12436 v h) (neg2 b40) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b62 : ¬ v 62 := u4x2 h.g19.c3534 b36 (neg2 b55) b42
  have b69 : ¬ v 69 := u8x0 (d12437 v h) (neg2 b40) b6 (neg2 b5) (neg2 b33) b35 b48 b36
  have b50 : ¬ v 50 := u4x3 (d11574 v h) b62 (neg2 b78) b69
  have b29 : v 29 := u4x0 h.g15.c3042 b50 b34 b35
  have b47 : v 47 := u10x0 (d12438 v h) b69 b62 (neg2 b57) (neg2 b40) b6 (neg2 b33) b35 b48 b36
  have b7 : ¬ v 7 := u4x2 h.g1.c125 (neg2 b5) (neg2 b47) (neg2 b49)
  have b43 : ¬ v 43 := u4x1 h.g3.c403 (neg2 b29) (neg2 b33) (neg2 b47)
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b70 : v 70 := u8x7 (d11170 v h) (neg2 b90) b6 b43 (neg2 b40) b34 b42 b7
  exact u4x4 h.g23.c4013 b43 b50 b48 (neg2 b70)

theorem d12440 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ ¬ v 57 ∨ v 6 ∨ v 34 ∨ v 35 ∨ v 36 := by
  apply Classical.byContradiction
  intro rejected
  have b7 : ¬ v 7 := fun z => rejected (Or.inl z)
  have b57 : v 57 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : ¬ v 42 := u2x0 (d12313 v h) b36
  have b85 : v 85 := u4x3 h.g46.c8080 b7 b35 b42
  have b90 : v 90 := u5x4 h.g48.c8377 (neg2 b57) b7 b35 b42
  have b76 : v 76 := u4x0 (d11636 v h) (neg2 b57) (neg2 b85) b36
  have b54 : ¬ v 54 := u4x2 h.g18.c3483 (neg2 b90) b34 b35
  exact u4x4 h.g5.c666 (neg2 b76) b6 b54 b7

theorem d12441 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 28 ∨ v 70 ∨ ¬ v 89 ∨ ¬ v 7 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b28 : v 28 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b19 : ¬ v 19 := u4x1 h.g0.c41 (neg2 b5) (neg2 b7) (neg2 b21)
  have b20 : ¬ v 20 := u4x0 h.g2.c252 (neg2 b27) (neg2 b21) (neg2 b28)
  exact u4x4 h.g12.c2329 (neg2 b89) b19 b20 b70

theorem d12442 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 21 ∨ ¬ v 77 ∨ ¬ v 82 ∨ v 54 ∨ v 62 := by
  apply Classical.byContradiction
  intro rejected
  have b14 : ¬ v 14 := fun z => rejected (Or.inl z)
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  have b20 : v 20 := u4x3 h.g11.c1989 (neg2 b77) b21 b54
  have b13 : v 13 := u4x3 h.g9.c1341 (neg2 b77) b14 b54
  have b12 : v 12 := u4x1 h.g9.c1488 (neg2 b82) b62 b14
  exact u4x4 h.g1.c145 (neg2 b12) (neg2 b19) (neg2 b13) (neg2 b20)

theorem d12443 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 77 ∨ ¬ v 82 ∨ v 50 ∨ ¬ v 90 ∨ v 64 ∨ v 54 ∨ v 70 ∨ ¬ v 43 ∨ ¬ v 89 ∨ ¬ v 7 ∨ v 62 ∨ ¬ v 5 ∨ ¬ v 49 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b64 : ¬ v 64 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b28 : v 28 := u4x3 h.g14.c2784 (neg2 b82) b26 b62
  have b27 : v 27 := u4x1 h.g15.c3004 (neg2 b90) b26 b70
  have b21 : ¬ v 21 := u7x0 (d12441 v h) (neg2 b27) (neg2 b28) b70 (neg2 b89) (neg2 b7) (neg2 b5)
  have b14 : v 14 := u6x0 (d12442 v h) b21 (neg2 b77) (neg2 b82) b54 b62
  have b8 : ¬ v 8 := u4x0 h.g1.c216 (neg2 b43) (neg2 b14) (neg2 b49)
  have b13 : ¬ v 13 := u4x0 h.g1.c168 (neg2 b27) (neg2 b14) (neg2 b28)
  exact u4x4 h.g8.c1096 b8 b50 b13 b64

theorem d12444 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 26 ∨ ¬ v 77 ∨ ¬ v 82 ∨ v 54 ∨ ¬ v 7 ∨ v 62 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : ¬ v 54 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u4x3 h.g11.c1989 (neg2 b77) b21 b54
  have b19 : v 19 := u4x1 h.g11.c2136 (neg2 b82) b62 b21
  exact u7x7 (d11073 v h) (neg2 b26) b54 (neg2 b20) (neg2 b77) (neg2 b19) (neg2 b7) (neg2 b5)

end Cached8101.SevenCore
