import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup24

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d15472 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 20 ∨ v 79 ∨ ¬ v 69 ∨ v 8 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : v 12 := u5x2 h.g11.c1237 b8 (neg2 b69) b79 b80
  have b41 : ¬ v 41 := u7x0 (d15471 v h) (neg2 b12) b80 b79 b77 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g3.c313 (neg2 b3) (neg2 b12) (neg2 b49)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15473 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 8 ∨ v 25 ∨ v 33 ∨ ¬ v 3 ∨ v 105 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b79 : ¬ v 79 := u8x0 (d15470 v h) (neg2 b74) (neg2 b69) b8 b25 b33 (neg2 b3) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b20 : v 20 := u3x2 h.g22.c3171 (neg2 b110) (neg2 b74)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b80 : v 80 := u8x0 (d15472 v h) (neg2 b20) b79 (neg2 b69) b8 b25 (neg2 b3) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d15474 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 70 ∨ v 8 ∨ v 25 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : ¬ v 78 := u5x0 (d15466 v h) (neg2 b79) b25 b33 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d15468 v h) (neg2 b79) b25 b33 (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b41 : ¬ v 41 := u8x1 (d12602 v h) (neg2 b17) (neg2 b20) b80 (neg2 b3) (neg2 b70) b78 b77
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d15475 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d15476 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 16 ∨ v 79 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g3.c287 (neg2 b3) (neg2 b16) (neg2 b41)
  exact u5x5 h.g18.c2332 b44 b77 b78 b79 b48

theorem d15477 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 25 ∨ v 33 ∨ ¬ v 3 ∨ v 105 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b101 : ¬ v 101 := u7x0 (d15473 v h) b8 b25 b33 (neg2 b3) b105 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u7x0 (d15474 v h) (neg2 b70) b8 b25 b33 (neg2 b3) (neg2 b225)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b80 : v 80 := u5x4 h.g11.c1201 b8 b77 (neg2 b70) b79
  have b78 : ¬ v 78 := u5x0 (d15475 v h) (neg2 b80) b25 b33 (neg2 b225)
  have b20 : v 20 := u8x2 (d15433 v h) b77 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b41 : ¬ v 41 := u8x0 (d15476 v h) (neg2 b20) b78 (neg2 b16) b79 b77 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b49)
  exact u5x5 h.g20.c2657 b52 b77 b78 b79 b56

theorem d15478 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 80 ∨ v 78 ∨ ¬ v 8 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d15479 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 8 ∨ v 25 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u5x0 (d15466 v h) (neg2 b79) b25 b33 (neg2 b225)
  have b80 : ¬ v 80 := u5x0 (d15468 v h) (neg2 b79) b25 b33 (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b41 : ¬ v 41 := u7x0 (d15478 v h) b80 b78 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d15480 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 80 ∨ v 79 ∨ ¬ v 8 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : v 44 := u7x3 (d15106 v h) b79 b80 b77 b20 (neg2 b41) (neg2 b17)
  exact u4x4 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41) (neg2 b44)

theorem d15481 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 79 ∨ ¬ v 8 ∨ v 25 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b22 : v 22 := u5x2 h.g13.c1454 b20 b77 b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49)
  exact u5x5 h.g20.c2673 b52 b77 b54 b79 b80

theorem d15482 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 78 ∨ v 79 ∨ ¬ v 8 ∨ v 77 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  have b48 : ¬ v 48 := u4x3 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41)
  exact u5x5 h.g18.c2332 b44 b77 b78 b79 b48

theorem d15483 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 33 ∨ ¬ v 3 ∨ v 105 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : ¬ v 25 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u6x0 (d15477 v h) b25 b33 (neg2 b3) b105 (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b79 : ¬ v 79 := u6x0 (d15479 v h) (neg2 b8) b25 b33 (neg2 b3) (neg2 b225)
  have b80 : v 80 := u6x0 (d15481 v h) b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)
  have b78 : ¬ v 78 := u5x0 (d15475 v h) (neg2 b80) b25 b33 (neg2 b225)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15482 v h) b78 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b49 : v 49 := u4x3 (d8045 v h) (neg2 b225) b25 b41
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b56 : ¬ v 56 := u4x3 h.g5.c455 (neg2 b17) (neg2 b24) (neg2 b49)
  exact u5x5 h.g20.c2657 b52 b77 b78 b79 b56

theorem d15484 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 77 ∨ v 20 ∨ v 80 ∨ v 76 ∨ v 78 ∨ ¬ v 79 ∨ v 8 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b23 : ¬ v 23 := u11x0 (d14976 v h) b12 (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1496 b20 b78 b23 b80
  have b73 : ¬ v 73 := u5x1 h.g13.c1469 b20 b78 b23 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b47 : v 47 := u5x3 h.g18.c2273 b43 b73 b46 b76
  have b14 : v 14 := u5x3 h.g12.c1252 b8 b10 b78 b80
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d15485 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 30 ∨ ¬ v 77 ∨ v 20 ∨ v 76 ∨ v 110 ∨ v 112 ∨ v 8 ∨ ¬ v 25 ∨ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b112 : ¬ v 112 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b75 : v 75 := u5x3 h.g9.c885 b5 b73 b11 b76
  exact u3x3 h.g22.c3179 (neg2 b111) (neg2 b75) b20

theorem d15487 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 236 ∨ v 130 ∨ v 238 ∨ v 29 ∨ ¬ v 10 ∨ ¬ v 88 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 237 ∨ v 129 ∨ v 27 ∨ v 128 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b44 : ¬ v 44 := fun z => rejected (Or.inl z)
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inl z))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b131 : ¬ v 131 := u3x0 h.g24.c3321 (neg2 b88) b44
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  have b45 : v 45 := u5x2 h.g41.c5359 b29 b132 b204 b240
  have b43 : v 43 := u5x2 h.g37.c4790 b27 b132 b204 b240
  exact u4x4 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43) (neg2 b45)

theorem d15488 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 7 ∨ ¬ v 2 ∨ ¬ v 88 ∨ v 119 ∨ v 227 ∨ ¬ v 18 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 237 ∨ v 129 ∨ ¬ v 77 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ ¬ v 25 ∨ v 128 ∨ v 118 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b10 : v 10 := u5x1 h.g12.c1252 b8 b78 b14 b80
  have b11 : v 11 := u4x1 (d7895 v h) b76 b5 b13
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b28 : ¬ v 28 := u4x2 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b30)
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b44 : v 44 := u19x0 (d15487 v h) b236 b130 b238 b29 (neg2 b10) (neg2 b88) b378 b322 b350 b376 b348 b320 b85 b237 b129 b27 b128 (neg2 b6)
  have b42 : ¬ v 42 := u4x2 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b44)
  have b46 : ¬ v 46 := u4x3 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44)
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d15489 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 2 ∨ v 101 ∨ v 41 ∨ ¬ v 79 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b68 : ¬ v 68 := u8x0 (d15258 v h) b205 b241 b169 b170 b242 b206 b9
  have b115 : v 115 := u9x0 (d15372 v h) (neg2 b21) b68 (neg2 b18) (neg2 b88) b101 b33 b41 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b59 : v 59 := u3x2 h.g22.c3142 (neg2 b106) (neg2 b94)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15490 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 20 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b77 : v 77 := u9x3 (d15072 v h) (neg2 b74) b20 b80 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b101 : ¬ v 101 := u11x0 (d15485 v h) (neg2 b30) (neg2 b77) b20 b76 b110 b112 b8 (neg2 b25) b5 (neg2 b17)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b41 : ¬ v 41 := u12x0 (d15484 v h) (neg2 b77) b20 b80 b76 b78 (neg2 b79) b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b237 : ¬ v 237 := u3x0 h.g31.c3999 (neg2 b74) b20
  have b129 : ¬ v 129 := u4x0 (d15019 v h) b20 b105 b8
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b21 : ¬ v 21 := u9x0 (d15489 v h) (neg2 b2) b101 b41 (neg2 b79) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b23 : v 23 := u5x3 h.g13.c1496 b20 b21 b78 b80
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b7 : ¬ v 7 := u27x1 (d15488 v h) (neg2 b23) (neg2 b2) (neg2 b88) b119 b227 (neg2 b18) b378 b322 b350 b376 b348 b320 b85 b237 b129 (neg2 b77) b80 (neg2 b79) b8 (neg2 b25) b128 b118 (neg2 b3) b5 (neg2 b6) (neg2 b17)
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d15491 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 45 ∨ v 270 ∨ v 199 ∨ ¬ v 208 ∨ ¬ v 88 ∨ v 22 ∨ v 20 ∨ v 80 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b75 : ¬ v 75 := u5x3 h.g13.c1493 b20 b21 b78 b80
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  exact u4x4 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b44) (neg2 b46)

theorem d15492 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b77 : v 77 := u9x3 (d15072 v h) (neg2 b74) b20 b80 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b41 : ¬ v 41 := u12x0 (d15484 v h) (neg2 b77) b20 b80 b76 b78 (neg2 b79) b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b101 : ¬ v 101 := u11x0 (d15485 v h) (neg2 b30) (neg2 b77) b20 b76 b110 b112 b8 (neg2 b25) b5 (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b2 : ¬ v 2 := u9x0 (d15490 v h) b20 b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  have b10 : ¬ v 10 := u15x0 (d15491 v h) (neg2 b45) b270 b199 (neg2 b208) (neg2 b88) b22 b20 b80 (neg2 b79) (neg2 b25) (neg2 b3) b5 (neg2 b6) (neg2 b17)
  have b71 : ¬ v 71 := u5x3 h.g12.c1249 b8 b10 b78 b80
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b32 : ¬ v 32 := u4x3 h.g1.c83 (neg2 b11) (neg2 b15) (neg2 b30)
  have b218 : v 218 := u5x1 (d15377 v h) b32 (neg2 b220) (neg2 b77) (neg2 b79)
  have b24 : v 24 := u3x2 h.g30.c3875 (neg2 b218) (neg2 b74)
  have b16 : v 16 := u3x2 h.g30.c3874 (neg2 b218) (neg2 b70)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d15493 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 88 ∨ v 73 ∨ ¬ v 14 ∨ ¬ v 77 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g18.c2274 b43 b73 b46 b47 (neg2 b88)

theorem d15494 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 77 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b20 : v 20 := u8x0 (d15492 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b71 : ¬ v 71 := u5x4 (d12033 v h) b8 (neg2 b69) b112 b110
  have b14 : v 14 := u5x3 h.g11.c1225 b8 (neg2 b69) b78 b80
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b75 : v 75 := u5x3 h.g9.c885 b5 b73 b11 b76
  have b67 : ¬ v 67 := u5x3 h.g9.c888 b5 b73 b11 b76
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b72 : ¬ v 72 := u6x4 (d13553 v h) b12 b174 b246 b210 b11
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b21 : v 21 := u5x1 h.g12.c1427 b18 b22 b71 b72
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b83 : ¬ v 83 := u3x1 h.g22.c3180 (neg2 b111) b36
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b41 : ¬ v 41 := u10x0 (d15493 v h) (neg2 b88) b73 (neg2 b14) (neg2 b77) (neg2 b79) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b17)
  have b223 : v 223 := u6x3 (d15332 v h) (neg2 b88) b33 b115 b41 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b60 : v 60 := u3x2 h.g22.c3183 (neg2 b111) (neg2 b95)
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b61 : ¬ v 61 := u4x3 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15495 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 88 ∨ v 22 ∨ ¬ v 77 ∨ v 196 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 127 ∨ v 231 ∨ v 195 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15496 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 7 ∨ v 41 ∨ ¬ v 88 ∨ v 233 ∨ v 27 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6549 (neg2 b204) b7
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d15497 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 41 ∨ ¬ v 88 ∨ v 101 ∨ ¬ v 20 ∨ ¬ v 79 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b21 : ¬ v 21 := u9x0 (d15489 v h) (neg2 b2) b101 b41 (neg2 b79) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b43 : v 43 := u8x0 (d15496 v h) b7 b41 (neg2 b88) b233 b27 b5 (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  exact u3x3 h.g46.c6549 (neg2 b275) (neg2 b204) b7

theorem d15498 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 70 ∨ ¬ v 74 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b218 : v 218 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b24 : v 24 := u3x2 h.g30.c3875 (neg2 b218) (neg2 b74)
  have b16 : v 16 := u3x2 h.g30.c3874 (neg2 b218) (neg2 b70)
  exact u4x4 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d15499 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b20 : v 20 := u8x0 (d15492 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b101 : ¬ v 101 := u9x0 (d15494 v h) (neg2 b77) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b41 : ¬ v 41 := u13x0 (d15495 v h) (neg2 b88) b22 (neg2 b77) b196 (neg2 b79) (neg2 b25) (neg2 b3) b127 b231 b195 (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b2 : ¬ v 2 := u10x0 (d15497 v h) b41 (neg2 b88) b101 (neg2 b20) (neg2 b79) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b32 : v 32 := u5x0 (d15377 v h) b218 (neg2 b220) (neg2 b77) (neg2 b79)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b271 : ¬ v 271 := u17x0 (d15387 v h) b16 b227 (neg2 b88) (neg2 b18) (neg2 b208) b122 b226 (neg2 b20) b228 b378 b322 b350 b376 b348 b320 b85
  have b7 : ¬ v 7 := u15x0 (d15388 v h) b271 b16 (neg2 b15) (neg2 b220) (neg2 b88) b4 b270 b194 b122 b130 b8 (neg2 b20) (neg2 b70) b128
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  exact u2x2 h.g45.c6496 (neg2 b269) b132

theorem d15500 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 101 ∨ v 41 ∨ v 71 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 76 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b30 : v 30 := u5x2 h.g14.c1701 b27 b73 (neg2 b79) b76
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b75 : v 75 := u4x0 (d7889 v h) b76 b11 b5
  have b68 : ¬ v 68 := u5x3 (d8301 v h) b11 b22 b209 b5
  have b67 : ¬ v 67 := u4x1 (d7892 v h) b76 b11 b5
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b45 : v 45 := u5x1 h.g17.c2141 b41 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b72 : ¬ v 72 := u6x4 (d13553 v h) b12 b174 b246 b210 b11
  have b21 : v 21 := u5x1 h.g12.c1427 b18 b22 b71 b72
  have b36 : ¬ v 36 := u4x2 h.g5.c411 (neg2 b20) (neg2 b21) (neg2 b37)
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45) (neg2 b47)

theorem d15501 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ ¬ v 101 ∨ ¬ v 20 ∨ v 76 ∨ ¬ v 79 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 265 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b30 : ¬ v 30 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b73 : v 73 := u5x1 h.g14.c1701 b27 b30 (neg2 b79) b76
  have b29 : v 29 := u5x1 h.g15.c1755 b27 b30 (neg2 b79) b76
  have b18 : v 18 := u3x2 h.g22.c3096 (neg2 b101) (neg2 b73)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b267 : ¬ v 267 := u2x1 h.g56.c7514 (neg2 b266)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b271 : v 271 := u4x2 h.g46.c6528 b269 b270 b272
  have b204 : ¬ v 204 := u3x1 h.g46.c6549 (neg2 b275) b7
  exact u2x2 h.g45.c6512 (neg2 b271) b204

theorem d15502 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 205 ∨ v 241 ∨ v 169 ∨ ¬ v 7 ∨ ¬ v 88 ∨ v 155 ∨ ¬ v 111 ∨ v 41 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 124 ∨ v 160 ∨ v 66 ∨ v 78 ∨ v 125 ∨ v 161 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b205 : ¬ v 205 := fun z => rejected (Or.inr (Or.inl z))
  have b241 : ¬ v 241 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b9 : ¬ v 9 := u4x1 h.g0.c47 (neg2 b7) (neg2 b20) (neg2 b21)
  have b242 : ¬ v 242 := u3x0 h.g32.c4033 (neg2 b79) b29
  have b206 : ¬ v 206 := u3x0 h.g29.c3801 (neg2 b79) b29
  have b170 : ¬ v 170 := u3x0 h.g27.c3569 (neg2 b79) b29
  have b68 : ¬ v 68 := u8x0 (d15258 v h) b205 b241 b169 b170 b242 b206 b9
  have b115 : ¬ v 115 := u14x0 (d15222 v h) b33 (neg2 b21) b68 (neg2 b111) (neg2 b20) b155 b124 b160 b125 b161 b123 b41 (neg2 b225)
  have b223 : v 223 := u6x3 (d15332 v h) (neg2 b88) b33 b115 b41 (neg2 b225)
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b67 : ¬ v 67 := u3x1 h.g30.c3906 (neg2 b223) b1
  have b60 : v 60 := u5x0 h.g21.c2983 b77 b78 (neg2 b95) b80
  have b57 : ¬ v 57 := u4x2 h.g5.c479 (neg2 b17) (neg2 b20) (neg2 b60)
  have b61 : ¬ v 61 := u4x3 h.g6.c495 (neg2 b20) (neg2 b21) (neg2 b60)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15503 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 10 ∨ ¬ v 7 ∨ ¬ v 88 ∨ v 18 ∨ ¬ v 69 ∨ v 23 ∨ ¬ v 111 ∨ v 41 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 124 ∨ v 160 ∨ v 66 ∨ v 78 ∨ ¬ v 74 ∨ v 125 ∨ v 161 ∨ ¬ v 79 ∨ v 8 ∨ ¬ v 25 ∨ v 33 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b169 : ¬ v 169 := u3x0 h.g26.c3559 (neg2 b70) b10
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b21 : ¬ v 21 := u23x0 (d15502 v h) b205 b241 b169 (neg2 b7) (neg2 b88) b155 (neg2 b111) b41 b77 (neg2 b20) b80 b124 b160 b66 b78 b125 b161 (neg2 b79) (neg2 b25) b33 b123 (neg2 b225)
  have b72 : v 72 := u5x4 h.g12.c1424 b18 b21 (neg2 b74) b23
  have b131 : ¬ v 131 := u3x0 h.g24.c3318 (neg2 b72) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4014 (neg2 b72) b8
  have b167 : ¬ v 167 := u3x0 h.g26.c3550 (neg2 b72) b8
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u13x13 (d15326 v h) (neg2 b69) b132 (neg2 b70) b166 b238 b202 b203 b167 b239 b8 (neg2 b20) b164 (neg2 b17)

theorem d15504 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 220 ∨ v 324 ∨ ¬ v 69 ∨ v 23 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 78 ∨ ¬ v 74 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 265 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b218 : ¬ v 218 := u3x0 h.g30.c3875 (neg2 b74) b24
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b184 : ¬ v 184 := u3x1 h.g45.c6478 (neg2 b266) b24
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b52 : v 52 := u5x0 h.g20.c2658 b77 b78 (neg2 b91) b80
  have b49 : v 49 := u5x0 (d8326 v h) b352 b380 (neg2 b225) b324
  exact u4x4 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49) (neg2 b52)

theorem d15505 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 7 ∨ v 32 ∨ v 18 ∨ v 26 ∨ ¬ v 69 ∨ v 23 ∨ ¬ v 111 ∨ v 41 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 124 ∨ v 160 ∨ v 66 ∨ v 78 ∨ ¬ v 74 ∨ v 125 ∨ v 161 ∨ ¬ v 79 ∨ v 8 ∨ ¬ v 25 ∨ v 33 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b111 : v 111 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b70 : ¬ v 70 := u25x0 (d15503 v h) b10 (neg2 b7) (neg2 b88) b18 (neg2 b69) b23 (neg2 b111) b41 b77 (neg2 b20) b80 b124 b160 b66 b78 (neg2 b74) b125 b161 (neg2 b79) b8 (neg2 b25) b33 b123 (neg2 b225)
  have b29 : v 29 := u5x1 h.g14.c1655 b26 b70 b71 b32
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b24 : v 24 := u5x4 h.g12.c1417 b18 b21 b70 b23
  have b172 : ¬ v 172 := u4x0 (d10770 v h) b265 b21 b10
  have b15 : ¬ v 15 := u4x1 h.g0.c50 (neg2 b7) (neg2 b20) (neg2 b24)
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b275 : ¬ v 275 := u3x0 h.g46.c6552 (neg2 b220) b15
  exact u4x4 (d8250 v h) b1 (neg2 b225) b275 b274

theorem d15506 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 32 ∨ v 18 ∨ v 26 ∨ v 236 ∨ v 200 ∨ v 164 ∨ v 31 ∨ v 23 ∨ v 166 ∨ v 130 ∨ v 238 ∨ v 202 ∨ ¬ v 74 ∨ v 8 ∨ ¬ v 25 ∨ v 128 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b32 : ¬ v 32 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b236 : ¬ v 236 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b200 : ¬ v 200 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b202 : ¬ v 202 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b72 : v 72 := u5x4 h.g12.c1424 b18 b21 (neg2 b74) b23
  have b70 : v 70 := u5x2 h.g14.c1661 b26 b29 b31 b32
  have b203 : ¬ v 203 := u3x0 h.g29.c3782 (neg2 b72) b8
  have b204 : v 204 := u10x7 (d15120 v h) (neg2 b72) b166 b130 b238 b236 b164 b128 b8 (neg2 b70)
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  exact u5x5 h.g29.c3788 (neg2 b204) b200 b201 b202 b203

theorem d15507 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 101 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b20 : v 20 := u8x0 (d15492 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b30 : v 30 := u10x0 (d15501 v h) (neg2 b101) (neg2 b20) b76 (neg2 b79) b27 (neg2 b25) (neg2 b3) b265 (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b77 : ¬ v 77 := u8x0 (d15499 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b41 : ¬ v 41 := u8x0 (d15469 v h) (neg2 b20) b80 b78 b8 b77 (neg2 b3) (neg2 b17)
  have b26 : ¬ v 26 := u15x0 (d15500 v h) (neg2 b101) b41 b71 b77 (neg2 b20) b80 b76 (neg2 b79) b27 (neg2 b25) b33 (neg2 b3) b5 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b236 : ¬ v 236 := u3x0 h.g31.c3990 (neg2 b69) b8
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b166 : ¬ v 166 := u3x0 h.g26.c3544 (neg2 b79) b28
  have b130 : ¬ v 130 := u3x0 h.g24.c3312 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b32 : ¬ v 32 := u14x0 (d15504 v h) (neg2 b220) b324 (neg2 b69) b23 b77 (neg2 b20) b80 b78 (neg2 b74) (neg2 b25) (neg2 b3) b265 (neg2 b225)
  have b10 : ¬ v 10 := u19x0 (d15506 v h) b32 b18 b26 b236 b200 b164 b31 b23 b166 b130 b238 b202 (neg2 b74) b8 (neg2 b25) b128 (neg2 b3) (neg2 b17)
  have b7 : ¬ v 7 := u25x1 (d15505 v h) b10 b32 b18 b26 (neg2 b69) b23 (neg2 b111) b41 b77 (neg2 b20) b80 b124 b160 b66 b78 (neg2 b74) b125 b161 (neg2 b79) b8 (neg2 b25) b33 b5 (neg2 b225)
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b21 : v 21 := u7x2 (d15293 v h) b265 b10 b7 b18 b27 b276
  have b43 : v 43 := u8x0 (d15496 v h) b7 b41 (neg2 b88) b233 b27 b5 (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b44 : ¬ v 44 := u4x2 h.g5.c439 (neg2 b20) (neg2 b21) (neg2 b45)
  exact u5x5 h.g18.c2336 b44 b77 b78 b47 b80

theorem d15508 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 7 ∨ v 324 ∨ ¬ v 69 ∨ v 41 ∨ ¬ v 14 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b67 : ¬ v 67 := u4x0 (d10343 v h) b110 b7 b5
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b43 : v 43 := u8x0 (d15496 v h) b7 b41 (neg2 b88) b233 b27 b5 (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b43) (neg2 b45)
  have b32 : ¬ v 32 := u14x0 (d15504 v h) (neg2 b220) b324 (neg2 b69) b23 b77 (neg2 b20) b80 b78 (neg2 b74) (neg2 b25) (neg2 b3) b265 (neg2 b225)
  have b44 : v 44 := u5x0 h.g18.c2336 b77 b78 b47 b80
  have b271 : ¬ v 271 := u3x0 h.g46.c6519 (neg2 b220) b32
  have b21 : ¬ v 21 := u4x1 h.g5.c439 (neg2 b20) (neg2 b44) (neg2 b45)
  have b267 : v 267 := u5x0 (d12977 v h) b271 b269 b265 b27
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  exact u2x2 h.g56.c7514 (neg2 b266) (neg2 b267)

theorem d15509 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u8x0 (d15492 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b77 : ¬ v 77 := u8x0 (d15499 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u8x0 (d15469 v h) (neg2 b20) b80 b78 b8 b77 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b71 : ¬ v 71 := u5x3 h.g11.c1195 b8 b77 b78 b80
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : ¬ v 26 := u15x0 (d15500 v h) (neg2 b101) b41 b71 b77 (neg2 b20) b80 b76 (neg2 b79) b27 (neg2 b25) b33 (neg2 b3) b5 (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b30 : v 30 := u10x0 (d15501 v h) (neg2 b101) (neg2 b20) b76 (neg2 b79) b27 (neg2 b25) (neg2 b3) b265 (neg2 b225)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b18 : v 18 := u9x0 (d15507 v h) (neg2 b101) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b88 : ¬ v 88 := u14x0 (d15508 v h) b7 b324 (neg2 b69) b41 (neg2 b14) b77 (neg2 b20) b80 (neg2 b79) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b155 : v 155 := u8x1 (d11105 v h) b88 b265 b156 b161 b160 b159 b154
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b321 : v 321 := u4x2 h.g50.c6942 (neg2 b86) b320 b322
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b212 : v 212 := u2x1 h.g50.c6926 (neg2 b321)
  exact u3x3 h.g45.c6484 (neg2 b267) (neg2 b212) b22

theorem d15510 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 14 ∨ v 77 ∨ ¬ v 20 ∨ v 80 ∨ v 78 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b52 : ¬ v 52 := u4x3 h.g5.c451 (neg2 b17) (neg2 b20) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d15511 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b20 : v 20 := u8x0 (d15492 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u8x0 (d15499 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b14 : v 14 := u5x3 h.g11.c1198 b8 b77 b78 b80
  have b41 : ¬ v 41 := u8x0 (d15469 v h) (neg2 b20) b80 b78 b8 b77 (neg2 b3) (neg2 b17)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b101 : ¬ v 101 := u8x0 (d15509 v h) b80 (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b2 : ¬ v 2 := u10x0 (d15497 v h) b41 (neg2 b88) b101 (neg2 b20) (neg2 b79) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b180 : ¬ v 180 := u3x1 h.g45.c6477 (neg2 b266) b23
  have b352 : ¬ v 352 := u2x0 h.g53.c7183 b180
  have b49 : ¬ v 49 := u8x0 (d15510 v h) (neg2 b14) b77 (neg2 b20) b80 b78 (neg2 b3) (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b91 : ¬ v 91 := u4x0 h.g53.c7199 b351 b352 b353
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  exact u2x2 h.g30.c3880 (neg2 b219) b91

theorem d15512 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b80 : v 80 := u7x0 (d15511 v h) (neg2 b79) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15513 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 80 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b69 : ¬ v 69 := u6x1 (d15256 v h) b80 b8 b79 b105 b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b77 : v 77 := u5x1 h.g11.c1201 b8 (neg2 b70) b79 b80
  have b237 : ¬ v 237 := u3x0 h.g31.c3998 (neg2 b70) b8
  have b129 : ¬ v 129 := u3x0 h.g24.c3302 (neg2 b70) b8
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b78 : v 78 := u8x2 (d15247 v h) b80 b8 (neg2 b70) b20 b79 (neg2 b3) (neg2 b17)
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b74 : ¬ v 74 := u5x2 h.g13.c1499 b20 b21 b79 b80
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b31 : v 31 := u5x3 h.g15.c1749 b27 b29 (neg2 b78) b76
  have b13 : v 13 := u5x3 h.g9.c873 b5 b73 b74 b76
  have b41 : ¬ v 41 := u7x0 (d12203 v h) (neg2 b3) b76 b74 (neg2 b6) b73 (neg2 b25)
  have b28 : ¬ v 28 := u4x2 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b31)
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b44 : v 44 := u19x0 (d15487 v h) b236 b130 b238 b29 (neg2 b10) (neg2 b88) b378 b322 b350 b376 b348 b320 b85 b237 b129 b27 b128 (neg2 b6)
  have b68 : v 68 := u9x2 (d15267 v h) (neg2 b88) (neg2 b10) b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b9 : ¬ v 9 := u4x1 h.g1.c131 (neg2 b7) (neg2 b44) (neg2 b45)
  exact u7x7 (d15261 v h) (neg2 b78) (neg2 b68) b170 b242 b206 b29 b9

theorem d15514 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ v 80 ∨ v 79 ∨ v 8 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b69 : ¬ v 69 := u6x1 (d15256 v h) b80 b8 b79 b105 b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b77 : v 77 := u5x1 h.g11.c1201 b8 (neg2 b70) b79 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b12 : v 12 := u12x0 (d14994 v h) (neg2 b20) (neg2 b7) (neg2 b77) b80 b8 b43 b27 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b225)
  have b46 : v 46 := u5x2 h.g19.c2402 b44 b45 b79 b80
  exact u4x4 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41) (neg2 b46)

theorem d15515 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 80 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u7x0 (d15513 v h) b80 b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u9x0 (d15514 v h) (neg2 b20) b80 b79 b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b69 : ¬ v 69 := u6x1 (d15256 v h) b80 b8 b79 b105 b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b74 : ¬ v 74 := u6x3 (d11500 v h) (neg2 b78) (neg2 b17) b27 b105 (neg2 b25)
  have b18 : ¬ v 18 := u6x0 (d15001 v h) (neg2 b20) (neg2 b78) (neg2 b7) (neg2 b25) (neg2 b17)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b170 : ¬ v 170 := u3x0 h.g27.c3568 (neg2 b75) b21
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b88 : v 88 := u16x0 (d15333 v h) (neg2 b7) b161 b156 b155 b101 b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b31 : v 31 := u5x3 h.g15.c1749 b27 b29 (neg2 b78) b76
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b68 : v 68 := u9x2 (d15267 v h) (neg2 b88) (neg2 b10) b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b9 : v 9 := u7x6 (d15261 v h) (neg2 b78) (neg2 b68) b170 b242 b206 b29
  have b15 : v 15 := u4x1 (d14365 v h) (neg2 b225) b2 (neg2 b68)
  have b158 : ¬ v 158 := u5x3 (d12488 v h) b2 b156 (neg2 b68) b155
  have b229 : ¬ v 229 := u3x0 h.g31.c3947 (neg2 b68) b2
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b16 : ¬ v 16 := u4x3 h.g0.c25 (neg2 b9) (neg2 b15) (neg2 b10)
  have b230 : v 230 := u5x4 h.g44.c6157 b16 b122 b158 (neg2 b220)
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d15517 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 208 ∨ ¬ v 158 ∨ ¬ v 18 ∨ v 78 ∨ ¬ v 20 ∨ v 80 ∨ v 79 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b346 : ¬ v 346 := u3x0 h.g52.c7138 (neg2 b208) b37
  have b374 : ¬ v 374 := u3x0 h.g55.c7370 (neg2 b208) b37
  have b318 : ¬ v 318 := u3x0 h.g49.c6906 (neg2 b208) b37
  have b34 : ¬ v 34 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b36)
  exact u7x7 (d14630 v h) b34 (neg2 b158) b346 b318 b374 b33 (neg2 b225)

theorem d15518 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 78 ∨ v 189 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 10 ∨ v 80 ∨ v 79 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b267 : ¬ v 267 := u3x0 h.g45.c6483 (neg2 b208) b21
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b37 : v 37 := u10x0 (d15517 v h) (neg2 b208) (neg2 b158) (neg2 b18) b78 (neg2 b20) b80 b79 b33 (neg2 b225)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g4.c351 (neg2 b6) (neg2 b10) (neg2 b59)
  have b60 : v 60 := u5x0 h.g21.c3034 b61 b78 b79 b80
  have b58 : v 58 := u5x2 (d9842 v h) b61 b57 (neg2 b208) (neg2 b158)
  exact u4x4 h.g5.c485 (neg2 b18) (neg2 b20) (neg2 b58) (neg2 b60)

theorem d15519 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ v 160 ∨ v 74 ∨ v 78 ∨ v 41 ∨ ¬ v 20 ∨ ¬ v 109 ∨ ¬ v 10 ∨ v 80 ∨ v 79 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b109 : v 109 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b68 : v 68 := u9x2 (d15267 v h) (neg2 b88) (neg2 b10) b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b162 : ¬ v 162 := u3x0 h.g26.c3516 (neg2 b68) b5
  have b234 : ¬ v 234 := u3x0 h.g31.c3980 (neg2 b68) b5
  have b13 : v 13 := u4x1 (d7878 v h) b74 b5 (neg2 b68)
  have b52 : v 52 := u13x0 (d15262 v h) b78 (neg2 b68) (neg2 b109) (neg2 b10) b80 b33 (neg2 b220) (neg2 b107) b79 (neg2 b3) (neg2 b6) (neg2 b225)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b55 : ¬ v 55 := u4x3 h.g1.c161 (neg2 b7) (neg2 b13) (neg2 b52)
  exact u5x5 h.g43.c5916 b23 b127 b163 b55 b235

theorem d15520 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 67 ∨ v 41 ∨ ¬ v 10 ∨ v 101 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b155 : v 155 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b86 : v 86 := u2x1 h.g25.c3466 (neg2 b155)
  have b4 : v 4 := u3x2 h.g25.c3468 (neg2 b155) (neg2 b70)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g17.c2150 b41 b45 (neg2 b86) b67 b68

theorem d15521 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : ¬ v 69 := u6x1 (d15256 v h) b80 b8 b79 b105 b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b20 : v 20 := u7x0 (d15513 v h) b80 b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u9x0 (d15514 v h) (neg2 b20) b80 b79 b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b78 : ¬ v 78 := u7x0 (d15515 v h) b80 b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b18 : ¬ v 18 := u12x0 (d15518 v h) b78 b189 (neg2 b20) (neg2 b7) (neg2 b10) b80 b79 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b155 : ¬ v 155 := u7x0 (d15520 v h) b67 b41 (neg2 b10) b101 b33 (neg2 b225)
  have b88 : v 88 := u16x0 (d15333 v h) (neg2 b7) b161 b156 b155 b101 b8 b18 b27 b378 b322 b350 b376 b348 b320 b85
  have b68 : v 68 := u9x2 (d15267 v h) (neg2 b88) (neg2 b10) b33 (neg2 b107) (neg2 b3) b41 (neg2 b6) (neg2 b225)
  have b160 : v 160 := u14x1 (d15519 v h) (neg2 b88) b74 b78 b41 (neg2 b20) (neg2 b109) (neg2 b10) b80 b79 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  exact u5x5 (d14709 v h) (neg2 b68) b222 b114 b33 (neg2 b225)

theorem d15522 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 20 ∨ v 111 ∨ v 8 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  exact u3x3 h.g22.c3171 (neg2 b110) (neg2 b74) b20

theorem d15523 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 157 ∨ v 154 ∨ v 155 ∨ v 196 ∨ v 43 ∨ v 198 ∨ v 195 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b87 : ¬ v 87 := u3x1 h.g28.c3745 (neg2 b197) b43
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  exact u2x2 h.g25.c3474 (neg2 b156) b87

theorem d15524 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 43 ∨ ¬ v 41 ∨ v 20 ∨ ¬ v 80 ∨ v 79 ∨ v 8 ∨ v 27 ∨ ¬ v 25 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u5x0 (d15522 v h) b20 b111 b8 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b267 : ¬ v 267 := u8x0 (d15523 v h) b157 b154 b155 b196 b43 b198 b195
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15525 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 161 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 25 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b266 : v 266 := u10x1 (d15408 v h) b265 (neg2 b80) b195 (neg2 b78) b27 b19 (neg2 b3) (neg2 b25) (neg2 b225)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d15526 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 20 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u5x0 (d15522 v h) b20 b111 b8 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b129 : ¬ v 129 := u4x0 (d15019 v h) b20 b105 b8
  have b80 : v 80 := u6x0 (d15521 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b74 : ¬ v 74 := u13x0 (d15524 v h) b43 (neg2 b41) b20 (neg2 b80) b79 b8 b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b78 : ¬ v 78 := u9x0 (d15525 v h) b161 (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b204 : ¬ v 204 := u12x3 (d15067 v h) b20 (neg2 b80) (neg2 b77) b8 b43 b27 b19 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b17)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b132 : v 132 := u9x0 (d15008 v h) b78 b14 b204 b8 (neg2 b3) (neg2 b41) (neg2 b25) (neg2 b6)
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b76 : ¬ v 76 := u3x1 h.g24.c3319 (neg2 b131) b20
  have b28 : v 28 := u3x2 h.g24.c3320 (neg2 b131) (neg2 b80)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  exact u4x4 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b28) (neg2 b31)

theorem d15527 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 155 ∨ ¬ v 77 ∨ ¬ v 18 ∨ v 196 ∨ v 41 ∨ v 20 ∨ ¬ v 80 ∨ v 79 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b301 : ¬ v 301 := u1x0 (d14336 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b304 : ¬ v 304 := u3x0 h.g48.c6786 (neg2 b225) b1
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b43 : v 43 := u8x5 (d15523 v h) (neg2 b267) b157 b154 b155 b196 b198 b195
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b359 : ¬ v 359 := u3x0 h.g53.c7244 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b67 : ¬ v 67 := u5x2 (d13177 v h) b5 b196 b198 (neg2 b199)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b66 : ¬ v 66 := u5x0 h.g48.c6793 b301 b302 b303 b304
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b49 : ¬ v 49 := u4x2 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b50)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43)
  have b351 : ¬ v 351 := u2x0 (d8079 v h) b49
  have b353 : ¬ v 353 := u3x0 h.g53.c7192 (neg2 b225) b49
  have b24 : v 24 := u5x4 h.g13.c1510 b20 b21 b22 b79
  have b68 : v 68 := u5x4 h.g17.c2141 b41 b45 b66 b67
  have b352 : v 352 := u4x2 h.g53.c7199 (neg2 b91) b351 b353
  have b56 : ¬ v 56 := u4x3 h.g5.c461 (neg2 b18) (neg2 b24) (neg2 b50)
  have b358 : v 358 := u5x2 h.g53.c7257 (neg2 b68) b357 b359 b360
  have b184 : ¬ v 184 := u3x1 h.g53.c7190 (neg2 b352) b56
  exact u2x2 h.g53.c7233 (neg2 b358) b184

theorem d15528 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 69 ∨ ¬ v 37 ∨ ¬ v 45 ∨ ¬ v 208 ∨ ¬ v 87 ∨ ¬ v 18 ∨ v 78 ∨ ¬ v 70 ∨ v 20 ∨ ¬ v 80 ∨ v 79 ∨ v 8 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b72 : ¬ v 72 := u5x4 h.g11.c1247 b8 b10 b78 b79
  have b16 : v 16 := u5x4 h.g12.c1248 b8 b10 b78 b79
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b21 : v 21 := u5x1 h.g13.c1492 b20 b78 b79 b24
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b46 : v 46 := u5x2 h.g17.c2189 b42 b69 (neg2 b87) b72
  have b206 : v 206 := u4x2 h.g29.c3813 (neg2 b208) b205 b207
  have b38 : ¬ v 38 := u4x1 h.g7.c639 (neg2 b37) (neg2 b45) (neg2 b46)
  have b71 : ¬ v 71 := u3x1 h.g29.c3799 (neg2 b206) b10
  exact u5x5 h.g15.c1861 b34 b69 b38 b71 b72

theorem d15529 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 20 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b41 : ¬ v 41 := u7x0 (d15526 v h) b20 b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u5x0 (d15522 v h) b20 b111 b8 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u6x0 (d15521 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b267 : ¬ v 267 := u13x0 (d15527 v h) b155 (neg2 b77) (neg2 b18) b196 b41 b20 (neg2 b80) b79 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b45 : v 45 := u3x2 h.g52.c7163 (neg2 b349) (neg2 b208)
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b69 : ¬ v 69 := u3x1 h.g22.c3162 (neg2 b109) b8
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  have b10 : v 10 := u16x0 (d15528 v h) b69 (neg2 b37) (neg2 b45) (neg2 b208) (neg2 b87) (neg2 b18) b78 (neg2 b70) b20 (neg2 b80) b79 b8 (neg2 b25) (neg2 b3) (neg2 b17)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b35 : ¬ v 35 := u4x2 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b37)
  have b76 : ¬ v 76 := u5x4 h.g13.c1500 b20 b21 (neg2 b74) b79
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b38 : v 38 := u5x2 h.g16.c1942 b35 b73 b75 b76
  exact u4x4 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45) (neg2 b46)

theorem d15530 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 23 ∨ ¬ v 31 ∨ ¬ v 77 ∨ v 235 ∨ v 166 ∨ v 238 ∨ v 130 ∨ v 164 ∨ ¬ v 70 ∨ v 129 ∨ v 20 ∨ ¬ v 80 ∨ v 8 ∨ v 128 ∨ v 127 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b166 : ¬ v 166 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b238 : ¬ v 238 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b130 : ¬ v 130 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b204 : ¬ v 204 := u5x3 h.g39.c5019 b20 b127 b163 b235
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b55 : v 55 := u5x3 h.g43.c5916 b23 b127 b163 b235
  have b28 : ¬ v 28 := u4x0 h.g7.c581 (neg2 b31) (neg2 b52) (neg2 b55)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u10x10 (d12969 v h) b8 (neg2 b70) b167 b239 b204 b166 b238 b236 b164 b132

theorem d15531 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 42 ∨ v 199 ∨ v 270 ∨ v 235 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 8 ∨ v 27 ∨ v 5 ∨ v 276 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b158 : ¬ v 158 := u5x2 h.g35.c4456 b18 b127 b199 b235
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b7 : v 7 := u5x3 (d12762 v h) b276 (neg2 b261) b270 b5
  exact u13x13 (d15268 v h) (neg2 b261) (neg2 b7) (neg2 b42) b8 b18 b27 b378 b322 b350 b376 b348 b320 b85

theorem d15532 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u6x0 (d15521 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b129 : ¬ v 129 := u4x0 (d15019 v h) b20 b105 b8
  have b101 : ¬ v 101 := u5x0 (d15522 v h) b20 b111 b8 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b201 : ¬ v 201 := u3x0 h.g29.c3766 (neg2 b70) b8
  have b41 : ¬ v 41 := u7x0 (d15526 v h) b20 b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b74 : ¬ v 74 := u7x0 (d15529 v h) b20 b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b78 : ¬ v 78 := u9x0 (d15525 v h) b161 (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b163 : v 163 := u16x0 (d15530 v h) b23 (neg2 b31) (neg2 b77) b235 b166 b238 b130 b164 (neg2 b70) b129 b20 (neg2 b80) b8 b128 b127
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b28 : ¬ v 28 := u4x0 h.g6.c553 (neg2 b31) (neg2 b44) (neg2 b47)
  have b131 : ¬ v 131 := u3x0 h.g24.c3320 (neg2 b80) b28
  have b239 : ¬ v 239 := u3x0 h.g32.c4016 (neg2 b80) b28
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b236 : ¬ v 236 := u3x0 h.g31.c3992 (neg2 b77) b28
  have b204 : ¬ v 204 := u6x5 (d15065 v h) b28 b201 b202 (neg2 b80) (neg2 b77)
  have b132 : ¬ v 132 := u5x0 h.g24.c3324 b128 b129 b130 b131
  exact u10x10 (d12969 v h) b8 (neg2 b70) b167 b239 b204 b166 b238 b236 b164 b132

theorem d15533 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 111 ∨ v 8 ∨ v 27 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b109 : ¬ v 109 := u3x0 h.g22.c3162 (neg2 b69) b8
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d15534 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 25 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b161 : v 161 := u9x1 (d15525 v h) (neg2 b78) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  exact u2x2 h.g22.c3143 (neg2 b107) b75

theorem d15535 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 41 ∨ v 78 ∨ ¬ v 70 ∨ ¬ v 20 ∨ v 79 ∨ v 8 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  exact u8x8 (d15476 v h) (neg2 b41) (neg2 b20) b78 (neg2 b16) b79 b77 (neg2 b3) (neg2 b17)

theorem d15536 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 46 ∨ ¬ v 77 ∨ v 43 ∨ v 101 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 25 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b267 : ¬ v 267 := u8x0 (d15523 v h) b157 b154 b155 b196 b43 b198 b195
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  exact u5x5 h.g42.c5603 b22 b127 b46 b199 b235

theorem d15537 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 79 ∨ v 8 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u5x0 (d15533 v h) b111 b8 b27 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b77 : v 77 := u9x0 (d15535 v h) (neg2 b41) b78 (neg2 b70) (neg2 b20) b79 b8 (neg2 b3) (neg2 b17)
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  have b74 : ¬ v 74 := u12x0 (d15536 v h) b46 (neg2 b77) b43 b101 (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b75 : v 75 := u5x3 h.g15.c1708 b27 (neg2 b77) b74 (neg2 b80)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b55 : v 55 := u5x3 h.g43.c5934 b23 b127 b47 b235
  have b199 : v 199 := u5x3 h.g43.c5928 b23 b127 b47 b235
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b261 : ¬ v 261 := u4x3 (d12763 v h) b276 b275 b5
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  exact u2x2 h.g50.c6951 (neg2 b324) b176

theorem d15538 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 18 ∨ v 196 ∨ v 110 ∨ ¬ v 20 ∨ v 198 ∨ v 111 ∨ v 19 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b2 : v 2 := u2x0 (d12936 v h) (neg2 b274)
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b109 : ¬ v 109 := u2x0 (d7936 v h) b7
  exact u4x4 h.g23.c3192 b109 b110 b111 b112

theorem d15539 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 194 ∨ v 23 ∨ v 2 ∨ ¬ v 13 ∨ ¬ v 216 ∨ v 75 ∨ v 4 ∨ ¬ v 74 ∨ ¬ v 80 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b31 : v 31 := u5x1 (d15062 v h) b23 (neg2 b74) (neg2 b80) (neg2 b77)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b46 : v 46 := u6x0 (d13966 v h) b273 b12 b194 b11 b2
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b47 : ¬ v 47 := u4x3 h.g6.c558 (neg2 b30) (neg2 b31) (neg2 b46)
  have b230 : ¬ v 230 := u6x0 (d10002 v h) b11 b305 b4 b273 b2
  exact u5x5 h.g43.c5850 b14 b122 b47 (neg2 b216) b230

theorem d15540 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 350 ∨ v 348 ∨ v 110 ∨ v 101 ∨ ¬ v 20 ∨ ¬ v 80 ∨ v 111 ∨ v 27 ∨ ¬ v 25 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b199 : ¬ v 199 := u10x0 (d15538 v h) (neg2 b18) b196 b110 (neg2 b20) b198 b111 b19 b5 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b77 : ¬ v 77 := u14x0 (d15539 v h) b194 b23 b2 (neg2 b13) (neg2 b216) b75 b4 (neg2 b74) (neg2 b80) b27 (neg2 b25) (neg2 b3) (neg2 b17)
  exact u2x2 h.g22.c3160 (neg2 b109) b77

theorem d15541 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ ¬ v 31 ∨ v 12 ∨ v 235 ∨ v 197 ∨ v 198 ∨ ¬ v 25 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u4x2 h.g36.c4609 b127 b163 b235
  have b55 : v 55 := u5x3 h.g43.c5916 b23 b127 b163 b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b49 : ¬ v 49 := u4x2 h.g6.c566 (neg2 b25) (neg2 b31) (neg2 b55)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b90 : v 90 := u2x1 h.g28.c3731 (neg2 b196)
  have b323 : ¬ v 323 := u2x0 (d8072 v h) b49
  have b325 : ¬ v 325 := u3x0 h.g50.c6960 (neg2 b225) b49
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b324 : v 324 := u4x2 h.g50.c6967 (neg2 b90) b323 b325
  exact u2x2 h.g50.c6951 (neg2 b324) b176

theorem d15542 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b80 : v 80 := u6x0 (d15521 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : v 20 := u6x0 (d15532 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u5x0 (d15533 v h) b111 b8 b27 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b41 : ¬ v 41 := u9x0 (d15537 v h) (neg2 b20) (neg2 b80) b79 b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b74 : ¬ v 74 := u14x0 (d15540 v h) b350 b348 b110 b101 (neg2 b20) (neg2 b80) b111 b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b163 : v 163 := u9x0 (d15541 v h) (neg2 b31) b12 b235 b197 b198 (neg2 b25) b5 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b18 : v 18 := u16x0 (d15531 v h) (neg2 b42) b199 b270 b235 b378 b322 b350 b376 b348 b320 b85 b8 b27 b5 b276
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b21 : ¬ v 21 := u4x1 h.g5.c430 (neg2 b18) (neg2 b42) (neg2 b45)
  have b29 : ¬ v 29 := u4x0 h.g6.c556 (neg2 b31) (neg2 b45) (neg2 b47)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b205 : v 205 := u4x1 h.g29.c3813 (neg2 b208) b206 b207
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b10 : v 10 := u3x2 h.g29.c3791 (neg2 b205) (neg2 b70)
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b43 : ¬ v 43 := u4x2 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b45)
  have b261 : ¬ v 261 := u3x0 h.g45.c6433 (neg2 b132) b8
  have b158 : ¬ v 158 := u11x4 (d15423 v h) (neg2 b107) b155 b43 b68 (neg2 b10) b33 (neg2 b3) b41 (neg2 b6) (neg2 b225)
  exact u2x2 (d12718 v h) b261 b158

theorem d15543 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ v 156 ∨ v 18 ∨ v 24 ∨ ¬ v 16 ∨ v 235 ∨ v 161 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 70 ∨ v 162 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b220 : ¬ v 220 := u5x3 h.g44.c6238 b24 b127 b163 b235
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  have b4 : ¬ v 4 := u4x0 h.g3.c321 (neg2 b16) (neg2 b50) (neg2 b56)
  have b88 : ¬ v 88 := u4x0 h.g55.c7406 b376 b377 b378
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  exact u7x7 (d15213 v h) b88 b156 b155 b160 b161 b18 b85

theorem d15544 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 42 ∨ v 18 ∨ v 235 ∨ v 378 ∨ v 322 ∨ v 350 ∨ v 376 ∨ v 348 ∨ v 320 ∨ v 85 ∨ v 8 ∨ v 27 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b322 : ¬ v 322 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b350 : ¬ v 350 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b199 : v 199 := u16x2 (d15531 v h) b18 (neg2 b42) b270 b235 b378 b322 b350 b376 b348 b320 b85 b8 b27 b5 b276
  exact u3x3 h.g46.c6548 (neg2 b275) (neg2 b199) b5

theorem d15545 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 66 ∨ ¬ v 16 ∨ v 235 ∨ v 161 ∨ ¬ v 75 ∨ v 67 ∨ v 41 ∨ v 101 ∨ v 162 ∨ v 8 ∨ v 27 ∨ v 33 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b160 : v 160 := u13x0 (d15543 v h) b156 b18 b24 (neg2 b16) b235 b161 b378 b376 b85 (neg2 b70) b162 b5
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b163 : ¬ v 163 := u15x0 (d15544 v h) (neg2 b42) b18 b235 b378 b322 b350 b376 b348 b320 b85 b8 b27 b5 (neg2 b225)
  have b50 : v 50 := u5x3 h.g35.c4453 b18 b127 b163 b235
  have b56 : v 56 := u5x3 h.g44.c6241 b24 b127 b163 b235
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g3.c315 (neg2 b3) (neg2 b16) (neg2 b56)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d15546 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 66 ∨ ¬ v 16 ∨ v 235 ∨ v 67 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b199 : v 199 := u4x2 h.g36.c4609 b127 b163 b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b48 : ¬ v 48 := u4x3 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b43)
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b45 : v 45 := u5x1 h.g17.c2143 b41 b66 b67 b48
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  exact u4x4 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43) (neg2 b45)

theorem d15547 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b79 : ¬ v 79 := u6x0 (d15512 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b80 : v 80 := u6x0 (d15521 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b20 : v 20 := u6x0 (d15532 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b167 : ¬ v 167 := u3x0 h.g26.c3552 (neg2 b80) b28
  have b101 : ¬ v 101 := u5x0 (d15533 v h) b111 b8 b27 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b165 : ¬ v 165 := u3x0 h.g26.c3534 (neg2 b70) b8
  have b41 : ¬ v 41 := u9x0 (d15537 v h) (neg2 b20) (neg2 b80) b79 b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b164 : ¬ v 164 := u2x0 h.g26.c3524 b85
  have b74 : ¬ v 74 := u14x0 (d15540 v h) b350 b348 b110 b101 (neg2 b20) (neg2 b80) b111 b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b77 : ¬ v 77 := u6x0 (d15542 v h) b8 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b16 : v 16 := u5x4 h.g11.c1203 b8 b77 (neg2 b70) b79
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b66 : ¬ v 66 := u9x0 (d7713 v h) b198 b162 b234 b5 b197 b161 b233 b24
  have b18 : v 18 := u16x0 (d15545 v h) b66 (neg2 b16) b235 b161 (neg2 b75) b67 b41 b101 b162 b8 b27 b33 (neg2 b3) b5 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b163 : v 163 := u8x0 (d15546 v h) b66 (neg2 b16) b235 b67 b41 (neg2 b6) (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b48 : v 48 := u5x2 h.g44.c6253 b24 b127 b199 b235
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b44 : ¬ v 44 := u4x3 h.g5.c429 (neg2 b18) (neg2 b20) (neg2 b42)
  have b10 : ¬ v 10 := u4x0 h.g3.c305 (neg2 b16) (neg2 b45) (neg2 b48)
  have b43 : ¬ v 43 := u4x2 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b48)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b204 : ¬ v 204 := u9x1 (d14880 v h) b44 b378 b322 b350 b376 b348 b320 b85
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b271 : ¬ v 271 := u2x0 h.g45.c6512 b204
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b166 : ¬ v 166 := u2x0 h.g26.c3540 b87
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b168 : ¬ v 168 := u5x0 h.g26.c3556 b164 b165 b166 b167
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b230 : v 230 := u5x4 h.g40.c5182 b10 b122 b158 (neg2 b208)
  exact u5x5 h.g36.c4583 b26 b34 b168 b204 (neg2 b230)

theorem d15548 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 76 ∨ ¬ v 79 ∨ ¬ v 106 ∨ ¬ v 101 ∨ v 80 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 127 ∨ v 231 ∨ v 195 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b77 : v 77 := u7x4 (d15478 v h) (neg2 b41) b80 b78 (neg2 b8) (neg2 b3) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b88 : ¬ v 88 := u13x1 (d15495 v h) (neg2 b41) b22 (neg2 b77) b196 (neg2 b79) (neg2 b25) (neg2 b3) b127 b231 b195 (neg2 b6) (neg2 b17)
  have b87 : ¬ v 87 := u5x3 h.g18.c2270 b43 b73 b46 b76
  exact u4x4 h.g17.c2086 b85 b86 b87 b88

theorem d15549 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 74 ∨ ¬ v 2 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  exact u4x4 (d10805 v h) b24 (neg2 b74) (neg2 b75) b15

theorem d15550 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 79 ∨ ¬ v 101 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inl z))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b176 : ¬ v 176 := u4x0 (d15219 v h) b22 b12 b18
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b75 : v 75 := u4x0 (d7889 v h) b76 b11 b5
  have b324 : ¬ v 324 := u2x0 h.g50.c6951 b176
  have b323 : ¬ v 323 := u2x0 h.g50.c6943 b140
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b32 : ¬ v 32 := u7x0 (d15549 v h) (neg2 b75) (neg2 b26) (neg2 b74) (neg2 b2) (neg2 b25) (neg2 b17)
  have b218 : v 218 := u5x1 (d15377 v h) b32 (neg2 b220) (neg2 b77) (neg2 b79)
  have b90 : v 90 := u2x1 h.g30.c3872 (neg2 b218)
  have b51 : v 51 := u3x2 h.g22.c3141 (neg2 b106) (neg2 b90)
  have b325 : v 325 := u4x3 h.g50.c6967 (neg2 b90) b323 b324
  have b49 : ¬ v 49 := u4x2 h.g3.c310 (neg2 b3) (neg2 b6) (neg2 b51)
  exact u3x3 h.g50.c6960 (neg2 b325) (neg2 b225) b49

theorem d15551 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 220 ∨ v 26 ∨ ¬ v 30 ∨ v 18 ∨ ¬ v 11 ∨ v 27 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b32 : ¬ v 32 := u4x3 h.g1.c83 (neg2 b11) (neg2 b15) (neg2 b30)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : ¬ v 271 := u3x0 h.g46.c6519 (neg2 b220) b32
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b261 : v 261 := u2x0 (d12718 v h) b158
  exact u2x2 h.g45.c6430 (neg2 b261) b122

theorem d15552 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 31 ∨ v 75 ∨ v 378 ∨ v 376 ∨ v 85 ∨ v 76 ∨ ¬ v 79 ∨ v 160 ∨ ¬ v 101 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b30 : v 30 := u5x2 h.g14.c1698 b27 b73 b75 b76
  have b26 : ¬ v 26 := u4x2 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b30)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b163 : ¬ v 163 := u9x0 (d15551 v h) (neg2 b220) b26 (neg2 b30) b18 (neg2 b11) b27 b5 (neg2 b225)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b218 : v 218 := u4x2 h.g30.c3888 (neg2 b220) b217 b219
  have b70 : ¬ v 70 := u3x1 h.g30.c3874 (neg2 b218) b16
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b29 : v 29 := u5x1 h.g14.c1661 b26 b70 b31 b32
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d15553 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 220 ∨ v 341 ∨ ¬ v 7 ∨ v 22 ∨ ¬ v 18 ∨ v 77 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ v 27 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b344 : v 344 := u10x7 (d14946 v h) b22 (neg2 b18) b342 (neg2 b2) b20 (neg2 b275) b80 b341 b77
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b235 : ¬ v 235 := u3x1 h.g52.c7119 (neg2 b344) b27
  have b48 : v 48 := u5x2 h.g44.c6256 b24 b127 (neg2 b220) b235
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  exact u4x4 h.g1.c134 (neg2 b7) (neg2 b15) (neg2 b44) (neg2 b48)

theorem d15555 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 341 ∨ ¬ v 7 ∨ v 22 ∨ ¬ v 18 ∨ v 77 ∨ v 378 ∨ v 376 ∨ v 161 ∨ v 160 ∨ ¬ v 2 ∨ v 80 ∨ v 20 ∨ v 27 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inl z))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b22 : ¬ v 22 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b220 : ¬ v 220 := u13x1 (d15553 v h) (neg2 b163) b341 (neg2 b7) b22 (neg2 b18) b77 (neg2 b2) b80 b20 b27 b5 (neg2 b225)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b377 : ¬ v 377 := u2x0 h.g55.c7390 b220
  exact u4x4 h.g55.c7406 (neg2 b88) b376 b377 b378

theorem d15556 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 101 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b41 : ¬ v 41 := u14x0 (d15548 v h) b76 (neg2 b79) (neg2 b106) (neg2 b101) b80 (neg2 b8) (neg2 b25) (neg2 b3) b127 b231 b195 (neg2 b6) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b77 : ¬ v 77 := u10x0 (d15550 v h) b378 b376 b85 (neg2 b79) (neg2 b101) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b75 : ¬ v 75 := u5x3 h.g13.c1439 b20 b77 b78 b80
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b31 : ¬ v 31 := u4x3 h.g4.c370 (neg2 b17) (neg2 b23) (neg2 b25)
  have b18 : v 18 := u15x0 (d15552 v h) b31 b75 b378 b376 b85 b76 (neg2 b79) b160 (neg2 b101) b27 (neg2 b25) (neg2 b3) b5 (neg2 b225)
  have b13 : ¬ v 13 := u4x1 h.g0.c40 (neg2 b2) (neg2 b18) (neg2 b23)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b341 : ¬ v 341 := u2x0 h.g52.c7092 b144
  have b163 : ¬ v 163 := u16x0 (d15555 v h) b341 (neg2 b7) b22 (neg2 b18) b77 b378 b376 b161 b160 (neg2 b2) b80 b20 b27 b5 (neg2 b225)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b212 : ¬ v 212 := u3x1 h.g45.c6484 (neg2 b267) b22
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b331 : ¬ v 331 := u3x0 h.g51.c7012 (neg2 b199) b5
  have b43 : v 43 := u4x1 (d8512 v h) b41 (neg2 b225) (neg2 b199)
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b330 : ¬ v 330 := u2x0 h.g50.c7001 b180
  have b86 : ¬ v 86 := u4x0 h.g50.c6942 b320 b321 b322
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b87 : ¬ v 87 := u5x3 h.g18.c2333 b44 b77 b78 b80
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b10 : v 10 := u3x1 (d12729 v h) (neg2 b172) b261
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  exact u4x4 h.g3.c295 (neg2 b6) (neg2 b10) (neg2 b43) (neg2 b45)

theorem d15557 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 79 ∨ v 78 ∨ v 80 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b44 : ¬ v 44 := u4x3 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b41)
  exact u7x7 (d15117 v h) b79 b44 b78 b80 b20 (neg2 b41) (neg2 b17)

theorem d15558 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ v 75 ∨ ¬ v 26 ∨ ¬ v 77 ∨ ¬ v 2 ∨ v 27 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b30 : v 30 := u5x2 h.g15.c1725 b27 (neg2 b77) b75 b76
  exact u4x4 h.g0.c67 (neg2 b2) (neg2 b11) (neg2 b26) (neg2 b30)

theorem d15559 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 10 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  exact u2x2 h.g46.c6537 (neg2 b274) b172

theorem d15560 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 132 ∨ ¬ v 122 ∨ ¬ v 163 ∨ v 119 ∨ v 18 ∨ ¬ v 7 ∨ v 129 ∨ v 160 ∨ ¬ v 2 ∨ v 20 ∨ v 128 ∨ v 118 ∨ v 19 ∨ v 159 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b132 : v 132 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : v 7 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b129 : ¬ v 129 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b131 : ¬ v 131 := u3x0 h.g24.c3319 (neg2 b76) b20
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b130 : ¬ v 130 := u3x0 h.g24.c3313 (neg2 b87) b44
  exact u5x5 h.g24.c3324 (neg2 b132) b128 b129 b130 b131

theorem d15561 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b79 : ¬ v 79 := u7x0 (d15556 v h) (neg2 b101) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b77 : v 77 := u5x1 h.g13.c1445 b20 (neg2 b74) b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b76 : ¬ v 76 := u15x0 (d15560 v h) (neg2 b132) (neg2 b122) (neg2 b163) b119 b18 (neg2 b7) b129 b160 (neg2 b2) b20 b128 b118 b19 b159
  have b75 : v 75 := u7x1 (d15558 v h) b76 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b130 : ¬ v 130 := u3x0 h.g24.c3311 (neg2 b75) b20
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b131 : v 131 := u5x4 h.g24.c3324 (neg2 b132) b128 b129 b130
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b44 : v 44 := u3x2 h.g24.c3321 (neg2 b131) (neg2 b88)
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  exact u4x4 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42) (neg2 b44)

theorem d15562 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15561 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b76 : ¬ v 76 := u12x0 (d15215 v h) b20 (neg2 b74) b233 b125 b197 b161 b123 b195 b231 b19 b159
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b41 : ¬ v 41 := u13x0 (d15495 v h) (neg2 b88) b22 (neg2 b77) b196 (neg2 b79) (neg2 b25) (neg2 b3) b127 b231 b195 (neg2 b6) (neg2 b17)
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b32 : v 32 := u5x0 (d15377 v h) b218 (neg2 b220) (neg2 b77) (neg2 b79)
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b25) (neg2 b32)
  have b267 : ¬ v 267 := u3x0 h.g45.c6486 (neg2 b220) b24
  have b307 : ¬ v 307 := u3x0 h.g48.c6817 (neg2 b220) b16
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b11 : ¬ v 11 := u4x0 h.g1.c83 (neg2 b15) (neg2 b30) (neg2 b32)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b75 : v 75 := u4x0 (d7889 v h) b76 b11 b5
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b21 : v 21 := u5x1 h.g13.c1502 b20 (neg2 b74) (neg2 b75) b80
  have b308 : v 308 := u5x4 h.g49.c6826 (neg2 b70) b305 b306 b307
  have b46 : v 46 := u5x2 h.g42.c5604 b22 b127 b199 (neg2 b248)
  have b2 : ¬ v 2 := u9x1 (d15489 v h) (neg2 b21) b101 b41 (neg2 b79) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b230 : ¬ v 230 := u3x1 h.g48.c6820 (neg2 b308) b4
  have b48 : ¬ v 48 := u4x3 h.g6.c559 (neg2 b30) (neg2 b32) (neg2 b46)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d15564 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 77 ∨ v 78 ∨ v 80 ∨ ¬ v 8 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  have b52 : ¬ v 52 := u4x3 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g5.c454 (neg2 b17) (neg2 b23) (neg2 b49)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d15565 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b101 : ¬ v 101 := u6x0 (d15561 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b77 : ¬ v 77 := u7x0 (d15562 v h) (neg2 b79) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u7x0 (d15478 v h) b80 b78 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b49 : ¬ v 49 := u7x0 (d15564 v h) b77 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b217 : ¬ v 217 := u2x0 h.g30.c3864 b89
  have b219 : v 219 := u4x3 h.g30.c3888 (neg2 b220) b217 b218
  have b91 : v 91 := u2x1 h.g30.c3880 (neg2 b219)
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b223 : ¬ v 223 := u3x0 h.g30.c3912 (neg2 b91) b49
  exact u6x6 (d15332 v h) (neg2 b88) b33 b115 b223 b41 (neg2 b225)

theorem d15566 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 41 ∨ ¬ v 21 ∨ ¬ v 18 ∨ v 101 ∨ v 33 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b68 : ¬ v 68 := u3x1 h.g26.c3516 (neg2 b162) b5
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b115 : v 115 := u9x0 (d15372 v h) (neg2 b21) b68 (neg2 b18) (neg2 b88) b101 b33 b41 (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u3x1 h.g23.c3210 (neg2 b115) b1
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b222 : v 222 := u5x2 h.g31.c3921 (neg2 b225) b221 b223 b224
  have b94 : v 94 := u2x1 h.g30.c3897 (neg2 b222)
  have b66 : ¬ v 66 := u2x0 (d12947 v h) (neg2 b222)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b61 : ¬ v 61 := u4x3 h.g5.c486 (neg2 b18) (neg2 b21) (neg2 b58)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15567 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 160 ∨ ¬ v 77 ∨ v 79 ∨ v 101 ∨ v 80 ∨ ¬ v 8 ∨ v 27 ∨ v 33 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b319 : ¬ v 319 := u3x0 h.g50.c6910 (neg2 b225) b33
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b21 : v 21 := u5x1 h.g13.c1499 b20 (neg2 b74) b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b162 : ¬ v 162 := u8x0 (d15566 v h) b41 (neg2 b21) (neg2 b18) b101 b33 b5 (neg2 b225)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b45 : v 45 := u3x2 h.g52.c7163 (neg2 b349) (neg2 b208)
  have b373 : ¬ v 373 := u5x1 (d14713 v h) (neg2 b158) (neg2 b21) (neg2 b266) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b37)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b42 : ¬ v 42 := u4x2 h.g5.c430 (neg2 b18) (neg2 b21) (neg2 b45)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b317 : ¬ v 317 := u3x0 h.g49.c6895 (neg2 b158) b34
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b83 : ¬ v 83 := u3x1 h.g25.c3479 (neg2 b156) b34
  have b39 : v 39 := u8x0 (d14602 v h) b83 b317 b373 (neg2 b216) b375 b319 b81
  have b84 : v 84 := u4x3 h.g15.c1761 b81 b82 b83
  have b47 : ¬ v 47 := u4x3 h.g7.c640 (neg2 b37) (neg2 b39) (neg2 b45)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b230 : v 230 := u5x4 h.g43.c5850 b14 b122 b47 (neg2 b216)
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d15568 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 160 ∨ ¬ v 77 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15561 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d15565 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u12x0 (d15567 v h) b160 (neg2 b77) b79 b101 b80 (neg2 b8) b27 b33 (neg2 b3) b5 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b78 : v 78 := u7x2 (d15557 v h) (neg2 b41) b79 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b31 : v 31 := u5x3 h.g15.c1722 b27 (neg2 b77) (neg2 b78) b76
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b47 : ¬ v 47 := u4x3 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41)
  have b2 : ¬ v 2 := u4x0 h.g0.c68 (neg2 b13) (neg2 b26) (neg2 b31)
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b10 : ¬ v 10 := u4x1 h.g3.c284 (neg2 b3) (neg2 b41) (neg2 b45)
  have b21 : ¬ v 21 := u4x1 h.g5.c424 (neg2 b17) (neg2 b41) (neg2 b45)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b158 : v 158 := u2x1 (d12718 v h) b261
  exact u3x3 h.g45.c6473 (neg2 b266) (neg2 b158) b18

theorem d15569 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 18 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d15570 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 2 ∨ v 74 ∨ v 160 ∨ ¬ v 77 ∨ v 101 ∨ v 27 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b31 : v 31 := u5x3 h.g15.c1722 b27 (neg2 b77) (neg2 b78) b76
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  exact u4x4 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26) (neg2 b31)

theorem d15571 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 74 ∨ v 160 ∨ ¬ v 77 ∨ v 79 ∨ v 101 ∨ v 80 ∨ v 20 ∨ v 27 ∨ ¬ v 25 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inl z))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b78 : ¬ v 78 := u9x0 (d15570 v h) (neg2 b2) b74 b160 (neg2 b77) b101 b27 b19 b5
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b26 : ¬ v 26 := u4x2 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b31)
  have b269 : v 269 := u5x2 (d12977 v h) b267 b271 b265 b27
  exact u3x3 h.g45.c6498 (neg2 b269) (neg2 b122) b26

theorem d15572 (v : Nat → Prop) (h : Inputs v) : v 160 ∨ ¬ v 77 ∨ v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : ¬ v 160 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u6x0 (d15565 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u6x0 (d15561 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b74 : ¬ v 74 := u12x0 (d15567 v h) b160 (neg2 b77) b79 b101 b80 (neg2 b8) b27 b33 (neg2 b3) b5 (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b41 : ¬ v 41 := u8x0 (d15568 v h) b160 (neg2 b77) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b18 : v 18 := u14x0 (d15571 v h) b74 b160 (neg2 b77) b79 b101 b80 b20 b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b162 : ¬ v 162 := u8x0 (d15566 v h) b41 (neg2 b21) (neg2 b18) b101 b33 b5 (neg2 b225)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u2x2 h.g45.c6471 (neg2 b266) b163

theorem d15573 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 79 ∨ v 101 ∨ v 80 ∨ ¬ v 8 ∨ v 27 ∨ v 33 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b74 : ¬ v 74 := u3x1 h.g26.c3502 (neg2 b160) b19
  have b78 : ¬ v 78 := u3x1 h.g26.c3503 (neg2 b160) b27
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b41 : ¬ v 41 := u7x0 (d15557 v h) b79 b78 b80 (neg2 b8) (neg2 b3) (neg2 b17)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b18 : ¬ v 18 := u4x0 h.g5.c430 (neg2 b21) (neg2 b42) (neg2 b45)
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b60 : v 60 := u5x4 h.g39.c5036 b20 b127 b44 b199
  have b235 : v 235 := u5x4 h.g39.c5034 b20 b127 b44 b199
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b58 : ¬ v 58 := u4x2 h.g2.c177 (neg2 b2) (neg2 b7) (neg2 b60)
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b96 : ¬ v 96 := u3x1 h.g23.c3257 (neg2 b121) b58
  exact u2x2 h.g31.c3979 (neg2 b234) b96

theorem d15574 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b101 : ¬ v 101 := u6x0 (d15561 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u6x0 (d15565 v h) b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b160 : ¬ v 160 := u11x0 (d15573 v h) b79 b101 b80 (neg2 b8) b27 b33 b19 (neg2 b3) b5 (neg2 b225)
  have b77 : ¬ v 77 := u7x1 (d15572 v h) b160 b80 b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b74 : ¬ v 74 := u5x2 h.g13.c1445 b20 b77 b79 b80
  have b41 : ¬ v 41 := u7x0 (d15480 v h) b80 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b106 : ¬ v 106 := u3x0 h.g22.c3138 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b224 : ¬ v 224 := u10x0 (d15209 v h) b156 b33 b155 b124 b160 b125 b161 b123 b41
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b68 : v 68 := u9x2 (d15276 v h) b116 (neg2 b29) b224 b101 b33 (neg2 b26) (neg2 b25) (neg2 b225)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b172 : ¬ v 172 := u3x1 h.g45.c6475 (neg2 b266) b21
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b241 : ¬ v 241 := u3x0 h.g32.c4023 (neg2 b70) b10
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  exact u7x7 (d13588 v h) b9 b206 b242 b172 b241 b205 (neg2 b68)

theorem d15575 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 74 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 126 ∨ v 20 ∨ v 27 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b235 : v 235 := u13x1 (d15101 v h) (neg2 b74) b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d15576 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 26 ∨ ¬ v 77 ∨ v 79 ∨ ¬ v 74 ∨ ¬ v 2 ∨ v 198 ∨ v 20 ∨ v 27 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b75 : ¬ v 75 := u3x1 h.g28.c3742 (neg2 b197) b19
  have b76 : ¬ v 76 := u5x4 h.g13.c1500 b20 b21 (neg2 b74) b79
  exact u7x7 (d15558 v h) b76 b75 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5

theorem d15577 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 110 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 126 ∨ v 20 ∨ v 27 ∨ ¬ v 25 ∨ v 128 ∨ v 118 ∨ v 19 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b128 : ¬ v 128 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b129 : ¬ v 129 := u3x0 h.g24.c3303 (neg2 b74) b20
  have b79 : ¬ v 79 := u10x0 (d15575 v h) (neg2 b74) b198 b234 b162 b126 b20 b27 b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b77 : v 77 := u2x1 h.g22.c3160 (neg2 b109)
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b267 : ¬ v 267 := u13x0 (d15576 v h) (neg2 b26) (neg2 b77) b79 (neg2 b74) (neg2 b2) b198 b20 b27 b19 (neg2 b3) b5 (neg2 b225)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b76 : v 76 := u7x0 (d15558 v h) b75 (neg2 b26) (neg2 b77) (neg2 b2) b27 b5
  have b21 : v 21 := u5x1 h.g13.c1500 b20 (neg2 b74) b79 (neg2 b76)
  have b132 : ¬ v 132 := u15x1 (d15560 v h) (neg2 b76) (neg2 b122) (neg2 b163) b119 b18 (neg2 b7) b129 b160 (neg2 b2) b20 b128 b118 b19 b159
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b269 : ¬ v 269 := u2x0 h.g45.c6496 b132
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  exact u4x4 h.g46.c6528 b269 b270 b271 b272

theorem d15578 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 126 ∨ v 20 ∨ v 27 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b74 : ¬ v 74 := u10x1 (d15575 v h) (neg2 b79) b198 b234 b162 b126 b20 b27 b19 b5
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  exact u2x2 h.g22.c3135 (neg2 b106) b74

theorem d15579 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 77 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b80 : v 80 := u5x0 (d15574 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u15x0 (d15577 v h) b110 b198 b234 b162 b126 b20 b27 (neg2 b25) b128 b118 b19 (neg2 b3) b5 (neg2 b225)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b79 : ¬ v 79 := u9x0 (d15578 v h) b198 b234 b162 b126 b20 b27 b19 b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b41 : v 41 := u13x5 (d15527 v h) (neg2 b267) b155 (neg2 b77) (neg2 b18) b196 b20 (neg2 b80) b79 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b43 : v 43 := u8x5 (d15523 v h) (neg2 b267) b157 b154 b155 b196 b198 b195
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d15580 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 77 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b80 : v 80 := u5x0 (d15574 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u15x0 (d15577 v h) b110 b198 b234 b162 b126 b20 b27 (neg2 b25) b128 b118 b19 (neg2 b3) b5 (neg2 b225)
  have b43 : ¬ v 43 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41)
  have b46 : ¬ v 46 := u7x0 (d15007 v h) (neg2 b77) (neg2 b80) b27 (neg2 b41) (neg2 b25) (neg2 b17)
  exact u12x12 (d15536 v h) (neg2 b74) b46 (neg2 b77) b43 b101 (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)

theorem d15581 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 74 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b80 : v 80 := u5x0 (d15574 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u9x0 (d15578 v h) b198 b234 b162 b126 b20 b27 b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u15x0 (d15577 v h) b110 b198 b234 b162 b126 b20 b27 (neg2 b25) b128 b118 b19 (neg2 b3) b5 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b267 : ¬ v 267 := u7x0 (d15579 v h) (neg2 b77) (neg2 b74) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b176 : ¬ v 176 := u3x1 h.g45.c6476 (neg2 b266) b22
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b41 : ¬ v 41 := u7x0 (d15580 v h) (neg2 b77) (neg2 b74) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b14 : ¬ v 14 := u4x3 h.g0.c21 (neg2 b7) (neg2 b13) (neg2 b8)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b31 : v 31 := u7x0 (d15026 v h) b214 b250 b142 b180 (neg2 b77) (neg2 b80)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b311 : ¬ v 311 := u3x0 h.g49.c6849 (neg2 b216) b23
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b212 : ¬ v 212 := u3x1 h.g46.c6550 (neg2 b275) b11
  have b309 : ¬ v 309 := u2x0 h.g49.c6827 b140
  have b248 : v 248 := u4x3 h.g41.c5422 b140 b176 b212
  have b312 : v 312 := u5x4 h.g49.c6859 (neg2 b74) b309 b310 b311
  have b46 : v 46 := u5x2 h.g42.c5604 b22 b127 b199 (neg2 b248)
  have b235 : ¬ v 235 := u3x1 h.g49.c6854 (neg2 b312) b19
  have b47 : ¬ v 47 := u4x3 h.g6.c558 (neg2 b30) (neg2 b31) (neg2 b46)
  exact u5x5 h.g43.c5931 b23 b127 b47 (neg2 b216) b235

theorem d15582 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b80 : v 80 := u5x0 (d15574 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u9x0 (d15578 v h) b198 b234 b162 b126 b20 b27 b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b77 : ¬ v 77 := u6x0 (d15581 v h) (neg2 b74) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u13x13 (d15101 v h) (neg2 b74) b235 b161 b197 b125 b198 b162 b126 b123 b159 b195 b20 b19

theorem d15583 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 235 ∨ v 161 ∨ v 197 ∨ v 74 ∨ v 101 ∨ ¬ v 80 ∨ ¬ v 8 ∨ v 27 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b163 : v 163 := u9x0 (d15541 v h) (neg2 b31) b12 b235 b197 b198 (neg2 b25) b5 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b41 : ¬ v 41 := u4x2 h.g3.c283 (neg2 b3) (neg2 b8) (neg2 b44)
  have b4 : ¬ v 4 := u4x0 h.g3.c289 (neg2 b8) (neg2 b42) (neg2 b44)
  have b26 : ¬ v 26 := u4x0 h.g6.c544 (neg2 b31) (neg2 b42) (neg2 b47)
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b18 : v 18 := u8x1 (d15425 v h) (neg2 b75) b119 b155 (neg2 b80) b118 b26 b154
  have b21 : ¬ v 21 := u4x1 h.g5.c430 (neg2 b18) (neg2 b42) (neg2 b45)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b44) (neg2 b45)
  have b29 : ¬ v 29 := u4x0 h.g6.c556 (neg2 b31) (neg2 b45) (neg2 b47)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  exact u4x4 h.g29.c3813 (neg2 b208) b205 b206 b207

theorem d15584 (v : Nat → Prop) (h : Inputs v) : v 163 ∨ v 235 ∨ ¬ v 8 ∨ ¬ v 3 ∨ v 5 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : ¬ v 163 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b52 : v 52 := u5x3 h.g39.c5022 b20 b127 b163 b235
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b53 : ¬ v 53 := u4x3 h.g3.c327 (neg2 b8) (neg2 b10) (neg2 b52)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d15585 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b128 : ¬ v 128 := u2x0 h.g24.c3292 b81
  have b25 : v 25 := u5x0 (d15483 v h) b33 (neg2 b3) b105 (neg2 b225)
  have b27 : ¬ v 27 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b25)
  have b8 : v 8 := u5x0 (d15547 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b80 : v 80 := u5x0 (d15574 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b101 : ¬ v 101 := u15x0 (d15577 v h) b110 b198 b234 b162 b126 b20 b27 (neg2 b25) b128 b118 b19 (neg2 b3) b5 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b79 : ¬ v 79 := u9x0 (d15578 v h) b198 b234 b162 b126 b20 b27 b19 b5
  have b74 : ¬ v 74 := u5x0 (d15582 v h) b33 (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b77 : ¬ v 77 := u14x0 (d15583 v h) b235 b161 b197 b74 b101 (neg2 b80) (neg2 b8) b27 (neg2 b25) b118 (neg2 b3) b5 (neg2 b225)
  have b24 : v 24 := u5x4 h.g13.c1438 b20 b77 b78 b79
  have b41 : ¬ v 41 := u7x0 (d15482 v h) b78 b79 (neg2 b8) b77 (neg2 b3) (neg2 b17)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b182 : ¬ v 182 := u3x0 h.g27.c3642 (neg2 b70) b16
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b163 : v 163 := u6x0 (d15584 v h) b235 (neg2 b8) (neg2 b3) b5 (neg2 b225)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b114 : ¬ v 114 := u3x0 h.g23.c3206 (neg2 b86) b41
  have b222 : ¬ v 222 := u3x0 h.g30.c3903 (neg2 b86) b41
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b44 : v 44 := u5x2 h.g39.c5034 b20 b127 b199 b235
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g3.c299 (neg2 b8) (neg2 b44) (neg2 b45)
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b205 : ¬ v 205 := u3x0 h.g29.c3791 (neg2 b70) b10
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b36 : ¬ v 36 := u4x0 h.g7.c635 (neg2 b37) (neg2 b44) (neg2 b45)
  have b183 : ¬ v 183 := u2x0 h.g27.c3648 b87
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b21 : ¬ v 21 := u4x0 h.g5.c417 (neg2 b24) (neg2 b37) (neg2 b40)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b207 : v 207 := u4x3 h.g29.c3813 (neg2 b208) b205 b206
  have b92 : v 92 := u2x1 h.g29.c3805 (neg2 b207)
  have b52 : v 52 := u5x0 h.g20.c2656 b77 b78 b79 (neg2 b92)
  have b49 : v 49 := u4x0 (d8179 v h) (neg2 b92) b380 (neg2 b225)
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d15586 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 8 ∨ ¬ v 74 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : v 79 := u5x3 h.g13.c1445 b20 b77 (neg2 b74) b80
  have b23 : v 23 := u5x3 h.g13.c1451 b20 b77 (neg2 b74) b80
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b78 : v 78 := u5x2 h.g11.c1198 b8 b77 b14 b80
  have b12 : v 12 := u5x2 h.g11.c1216 b8 b77 b14 b80
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b49 : ¬ v 49 := u8x3 (d14967 v h) b20 (neg2 b12) b8 b80 (neg2 b3) b25 (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b168 : v 168 := u4x0 (d8027 v h) b25 b49 (neg2 b225)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : ¬ v 266 := u3x0 h.g45.c6474 (neg2 b168) b20
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d15587 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 162 ∨ v 68 ∨ ¬ v 79 ∨ v 160 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b29 : v 29 := u5x1 h.g13.c1575 b25 b66 (neg2 b79) b68
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  exact u5x5 h.g20.c2791 b57 b61 b66 b67 b68

theorem d15588 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b66 : v 66 := u9x0 (d15587 v h) b162 b68 (neg2 b79) b160 (neg2 b27) (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  exact u7x7 (d12483 v h) (neg2 b84) b35 b197 b161 b160 b196 b5

theorem d15589 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 74 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b79 : ¬ v 79 := u6x0 (d15588 v h) (neg2 b74) (neg2 b27) (neg2 b3) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : v 20 := u8x0 (d15586 v h) b8 (neg2 b74) (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b12 : v 12 := u5x2 h.g11.c1210 b8 b77 b79 b80
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g3.c257 (neg2 b3) (neg2 b12) (neg2 b33) (neg2 b38)

theorem d15590 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b79 : ¬ v 79 := u6x0 (d15588 v h) (neg2 b74) (neg2 b27) (neg2 b3) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u7x0 (d15589 v h) (neg2 b74) (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  exact u6x6 (d15481 v h) b80 b79 (neg2 b8) b25 (neg2 b3) (neg2 b225)

theorem d15591 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 223 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u6x0 (d15590 v h) (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b138 : ¬ v 138 := u2x0 h.g24.c3358 b83
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b39 : ¬ v 39 := u4x3 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b33)
  have b20 : v 20 := u3x2 h.g22.c3179 (neg2 b111) (neg2 b75)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b78 : v 78 := u5x2 h.g16.c2011 b36 b77 b39 b80
  have b38 : v 38 := u5x2 h.g17.c2029 b36 b77 b39 b80
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b22 : ¬ v 22 := u4x1 h.g4.c397 (neg2 b17) (neg2 b33) (neg2 b38)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b81 : ¬ v 81 := u5x1 h.g16.c1958 b35 b74 b39 (neg2 b84)
  have b73 : v 73 := u5x1 h.g16.c1931 b35 b74 b39 (neg2 b84)
  have b37 : v 37 := u5x1 h.g16.c1985 b35 b74 b39 (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b61 : ¬ v 61 := u4x3 h.g8.c676 (neg2 b33) (neg2 b37) (neg2 b57)
  have b59 : ¬ v 59 := u4x3 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g4.c342 (neg2 b3) (neg2 b14) (neg2 b57)
  have b76 : ¬ v 76 := u8x7 (d11785 v h) b22 b173 b209 b137 b138 (neg2 b75) b245
  exact u5x5 h.g21.c2959 b59 b61 b74 b63 b76

theorem d15592 (v : Nat → Prop) (h : Inputs v) : v 223 ∨ ¬ v 27 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b223 : ¬ v 223 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u6x0 (d15590 v h) (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u7x0 (d15591 v h) b223 (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b22 : v 22 := u5x2 h.g13.c1457 b20 b77 (neg2 b75) b80
  have b78 : v 78 := u5x2 h.g13.c1439 b20 b77 (neg2 b75) b80
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b114 : ¬ v 114 := u3x0 h.g23.c3205 (neg2 b78) b25
  have b222 : ¬ v 222 := u3x0 h.g30.c3901 (neg2 b78) b25
  have b39 : v 39 := u5x3 h.g17.c2029 b36 b77 b38 b80
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b60 : ¬ v 60 := u4x3 h.g4.c339 (neg2 b3) (neg2 b8) (neg2 b57)
  have b62 : ¬ v 62 := u4x3 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b57)
  have b63 : ¬ v 63 := u4x3 h.g8.c678 (neg2 b33) (neg2 b39) (neg2 b57)
  exact u5x5 h.g21.c3004 b60 b77 b62 b63 b80

theorem d15593 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b74 : ¬ v 74 := u6x0 (d15590 v h) (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b223 : v 223 := u6x0 (d15592 v h) (neg2 b27) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u3x1 h.g30.c3909 (neg2 b223) b25
  have b8 : ¬ v 8 := u6x2 (d15481 v h) b80 b79 b25 (neg2 b3) (neg2 b225)
  exact u5x5 h.g11.c1201 b8 b77 (neg2 b70) b79 b80

theorem d15594 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 74 ∨ ¬ v 25 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b27 : ¬ v 27 := u5x0 (d15593 v h) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b73 : v 73 := u4x1 (d11400 v h) b76 (neg2 b33) (neg2 b25)
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b18 : v 18 := u3x0 (d15000 v h) (neg2 b74) (neg2 b73)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b77 : v 77 := u7x6 (d12514 v h) b78 (neg2 b3) (neg2 b17) (neg2 b83) b80 (neg2 b33)
  have b156 : ¬ v 156 := u3x0 h.g25.c3479 (neg2 b83) b34
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b101 : ¬ v 101 := u3x0 h.g22.c3097 (neg2 b77) b26
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b218 : ¬ v 218 := u5x0 (d15498 v h) (neg2 b70) (neg2 b74) (neg2 b3) (neg2 b17)
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b37 : v 37 := u5x1 h.g16.c1999 b35 b38 (neg2 b83) b76
  have b41 : ¬ v 41 := u13x0 (d15495 v h) (neg2 b88) b22 (neg2 b77) b196 (neg2 b79) (neg2 b25) (neg2 b3) b127 b231 b195 (neg2 b6) (neg2 b17)
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b10 : ¬ v 10 := u4x1 h.g3.c256 (neg2 b3) (neg2 b33) (neg2 b37)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b266 : v 266 := u6x1 (d12257 v h) b265 b276 b273 b10 b21
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b235 : ¬ v 235 := u5x4 h.g36.c4674 b5 b35 (neg2 b163) b189
  have b32 : v 32 := u5x0 (d15377 v h) b218 (neg2 b220) (neg2 b77) (neg2 b79)
  have b46 : v 46 := u5x2 h.g42.c5603 b22 b127 b199 b235
  have b24 : ¬ v 24 := u4x1 h.g4.c371 (neg2 b17) (neg2 b25) (neg2 b32)
  have b48 : ¬ v 48 := u4x3 h.g6.c559 (neg2 b30) (neg2 b32) (neg2 b46)
  exact u5x5 h.g44.c6256 b24 b127 b48 (neg2 b220) b235

theorem d15595 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ v 79 ∨ v 78 ∨ v 80 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c256 (neg2 b3) (neg2 b10) (neg2 b33)
  have b20 : v 20 := u5x0 h.g13.c1490 b21 b78 b79 b80
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  exact u4x4 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33) (neg2 b36)

theorem d15596 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 78 ∨ ¬ v 17 ∨ v 80 ∨ ¬ v 33 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b10 : ¬ v 10 := u7x0 (d15595 v h) b79 b78 b80 (neg2 b33) (neg2 b3) (neg2 b17)
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b37 : v 37 := u5x1 h.g17.c2059 b36 b78 b79 b80
  exact u4x4 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b33) (neg2 b37)

theorem d15597 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 25 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b27 : ¬ v 27 := u5x0 (d15593 v h) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : ¬ v 78 := u6x0 (d11500 v h) (neg2 b17) b27 (neg2 b74) b105 (neg2 b25)
  have b79 : ¬ v 79 := u7x0 (d15594 v h) (neg2 b74) (neg2 b25) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  exact u6x6 (d15596 v h) b79 b78 (neg2 b17) b80 (neg2 b33) (neg2 b3)

theorem d15598 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b27 : ¬ v 27 := u5x0 (d15593 v h) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u6x0 (d15597 v h) (neg2 b25) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b78 : v 78 := u6x1 (d15596 v h) b79 (neg2 b17) b80 (neg2 b33) (neg2 b3)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  exact u2x2 h.g23.c3201 (neg2 b114) b82

theorem d15599 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 25 ∨ v 27 ∨ v 35 ∨ ¬ v 33 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d15600 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : ¬ v 27 := u5x0 (d15593 v h) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u5x0 (d15598 v h) b80 (neg2 b3) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u7x0 (d15599 v h) b25 b27 b35 (neg2 b33) b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : ¬ v 8 := u6x2 (d15481 v h) b80 b79 b25 (neg2 b3) (neg2 b225)
  have b70 : ¬ v 70 := u5x2 h.g11.c1201 b8 b77 b79 b80
  have b101 : ¬ v 101 := u5x0 (d15533 v h) b111 b8 b27 b105
  exact u2x2 (d12720 v h) b101 b70

theorem d15601 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b357 : ¬ v 357 := u1x0 (d14338 v h) 
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b360 : ¬ v 360 := u3x0 h.g53.c7250 (neg2 b225) b1
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b25 : ¬ v 25 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b27)
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u6x0 (d14895 v h) (neg2 b80) (neg2 b3) b25 (neg2 b6) (neg2 b225)
  have b66 : ¬ v 66 := u5x0 (d8638 v h) b1 b116 b35 b5
  have b29 : v 29 := u5x1 h.g13.c1573 b25 b66 b67 (neg2 b80)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b358 : ¬ v 358 := u3x0 h.g53.c7236 (neg2 b163) b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b61 : ¬ v 61 := u4x3 h.g7.c603 (neg2 b27) (neg2 b29) (neg2 b59)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b326 : ¬ v 326 := u2x0 (d8073 v h) b57
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b79 : ¬ v 79 := u5x0 (d14899 v h) b57 (neg2 b80) b25 (neg2 b225)
  have b68 : v 68 := u5x4 h.g20.c2791 b57 b61 b66 b67
  have b64 : v 64 := u5x4 h.g20.c2793 b57 b61 b66 b67
  have b328 : ¬ v 328 := u3x0 h.g50.c6989 (neg2 b208) b61
  have b356 : ¬ v 356 := u3x0 h.g53.c7221 (neg2 b208) b61
  have b384 : ¬ v 384 := u3x0 h.g56.c7453 (neg2 b208) b61
  have b359 : v 359 := u5x3 h.g53.c7257 (neg2 b68) b357 b358 b360
  have b16 : ¬ v 16 := u4x1 h.g4.c354 (neg2 b6) (neg2 b59) (neg2 b64)
  have b32 : ¬ v 32 := u4x1 h.g7.c606 (neg2 b27) (neg2 b59) (neg2 b64)
  have b220 : v 220 := u2x1 h.g53.c7241 (neg2 b359)
  have b271 : ¬ v 271 := u3x0 h.g46.c6519 (neg2 b220) b32
  have b315 : ¬ v 315 := u3x0 h.g49.c6883 (neg2 b220) b32
  have b20 : v 20 := u5x1 (d10668 v h) b267 b265 b269 b271
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b78 : v 78 := u5x2 h.g12.c1248 b8 b10 b79 b16
  have b60 : v 60 := u9x0 (d9087 v h) (neg2 b168) b382 b354 b326 b93 b356 b328 b384
  have b314 : v 314 := u5x2 h.g49.c6892 (neg2 b78) b313 b315 b316
  have b28 : ¬ v 28 := u4x1 h.g7.c602 (neg2 b27) (neg2 b59) (neg2 b60)
  exact u3x3 h.g49.c6872 (neg2 b314) (neg2 b168) b28

theorem d15602 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 198 ∨ v 234 ∨ v 162 ∨ v 27 ∨ v 19 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15603 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 20 ∨ ¬ v 77 ∨ v 155 ∨ ¬ v 18 ∨ v 196 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b41 : v 41 := u13x5 (d15527 v h) (neg2 b267) b155 (neg2 b77) (neg2 b18) b196 b20 (neg2 b80) b79 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b43 : v 43 := u8x5 (d15523 v h) (neg2 b267) b157 b154 b155 b196 b198 b195
  exact u4x4 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b41) (neg2 b43)

theorem d15604 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 77 ∨ v 101 ∨ ¬ v 74 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b114 : ¬ v 114 := u5x0 (d11283 v h) b35 (neg2 b74) b105 (neg2 b33)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b267 : ¬ v 267 := u10x0 (d15603 v h) b20 (neg2 b77) b155 (neg2 b18) b196 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b83 : ¬ v 83 := u3x1 h.g26.c3512 (neg2 b161) b35
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b30 : v 30 := u5x2 h.g15.c1726 b27 (neg2 b77) b75 (neg2 b80)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b73 : ¬ v 73 := u3x1 h.g22.c3163 (neg2 b109) b20
  exact u5x5 h.g16.c1943 b35 b73 b38 b75 (neg2 b84)

theorem d15605 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 8 ∨ ¬ v 74 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b101 : ¬ v 101 := u5x0 (d15533 v h) b111 b8 b27 b105
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b41 : ¬ v 41 := u9x0 (d15537 v h) (neg2 b20) (neg2 b80) b79 b8 (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  exact u14x14 (d15540 v h) (neg2 b74) b350 b348 b110 b101 (neg2 b20) (neg2 b80) b111 b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)

theorem d15606 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ ¬ v 74 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b101 : ¬ v 101 := u5x0 (d15533 v h) b111 b8 b27 b105
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b20 : ¬ v 20 := u7x0 (d15605 v h) b8 (neg2 b74) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b77 : v 77 := u8x0 (d15433 v h) b8 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  exact u8x8 (d15604 v h) b20 (neg2 b77) b101 (neg2 b74) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)

theorem d15607 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 74 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b8 : v 8 := u6x0 (d15606 v h) (neg2 b74) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b28 : ¬ v 28 := u4x3 h.g2.c227 (neg2 b3) (neg2 b8) (neg2 b25)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b101 : v 101 := u8x2 (d15604 v h) b20 (neg2 b77) (neg2 b74) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b128 : ¬ v 128 := u3x0 h.g24.c3296 (neg2 b77) b28
  have b69 : v 69 := u2x1 h.g22.c3094 (neg2 b101)
  have b26 : v 26 := u3x2 h.g22.c3097 (neg2 b101) (neg2 b77)
  have b118 : v 118 := u15x10 (d15577 v h) (neg2 b101) b110 b198 b234 b162 b126 b20 b27 (neg2 b25) b128 b19 (neg2 b3) b5 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  exact u3x3 h.g23.c3228 (neg2 b118) (neg2 b69) b4

theorem d15608 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b8 : v 8 := u6x0 (d15606 v h) (neg2 b74) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u4x3 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  have b77 : ¬ v 77 := u6x0 (d15607 v h) (neg2 b74) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b24 : v 24 := u5x4 h.g13.c1447 b20 b77 (neg2 b74) b79
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  exact u4x4 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33) (neg2 b40)

theorem d15609 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b74 : ¬ v 74 := u5x0 (d15608 v h) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b120 : ¬ v 120 := u2x0 h.g23.c3242 b83
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b12 : ¬ v 12 := u7x0 (d15030 v h) (neg2 b77) (neg2 b80) b27 (neg2 b3) (neg2 b25) (neg2 b17)
  have b31 : v 31 := u5x3 h.g15.c1714 b27 (neg2 b77) b74 (neg2 b80)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c510 (neg2 b25) (neg2 b31) (neg2 b33)
  have b163 : v 163 := u9x0 (d15541 v h) (neg2 b31) b12 b235 b197 b198 (neg2 b25) b5 (neg2 b225)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b82 : ¬ v 82 := u11x1 (d15066 v h) b35 b39 b23 (neg2 b75) b198 b234 b162 (neg2 b77) b27 b19
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b199 : ¬ v 199 := u5x0 (d8291 v h) b1 (neg2 b163) b35 b5
  have b160 : v 160 := u5x2 h.g26.c3523 (neg2 b163) b159 b161 b162
  have b114 : ¬ v 114 := u2x0 h.g23.c3201 b82
  have b119 : ¬ v 119 := u2x0 h.g23.c3234 b82
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b66 : ¬ v 66 := u3x1 h.g26.c3500 (neg2 b160) b5
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b59 : v 59 := u5x4 h.g36.c4675 b5 b35 (neg2 b163) b189
  have b41 : ¬ v 41 := u4x2 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b47)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b45 : v 45 := u5x1 h.g17.c2150 b41 (neg2 b86) b67 b68
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b57 : ¬ v 57 := u4x2 h.g4.c338 (neg2 b3) (neg2 b6) (neg2 b59)
  have b26 : ¬ v 26 := u4x0 h.g6.c544 (neg2 b31) (neg2 b42) (neg2 b47)
  have b37 : v 37 := u5x1 h.g16.c1985 b35 b74 b39 (neg2 b84)
  have b13 : v 13 := u6x4 (d11343 v h) (neg2 b84) b250 b214 b178 b39
  have b61 : v 61 := u5x1 h.g20.c2791 b57 b66 b67 b68
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b118 : ¬ v 118 := u3x0 h.g23.c3230 (neg2 b77) b26
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b2 : ¬ v 2 := u4x0 h.g1.c124 (neg2 b13) (neg2 b42) (neg2 b47)
  have b58 : ¬ v 58 := u4x2 h.g8.c738 (neg2 b42) (neg2 b45) (neg2 b61)
  have b63 : ¬ v 63 := u4x3 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b158 : ¬ v 158 := u5x2 h.g35.c4431 b2 b34 b189 b58
  exact u5x5 h.g43.c5831 b14 b122 b158 b194 b63

theorem d15610 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 77 ∨ ¬ v 70 ∨ ¬ v 75 ∨ v 78 ∨ v 79 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b24 : v 24 := u5x4 h.g13.c1441 b20 b77 b78 (neg2 b75)
  have b8 : v 8 := u8x1 (d15433 v h) b77 b20 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b40 : ¬ v 40 := u4x3 h.g4.c399 (neg2 b17) (neg2 b24) (neg2 b33)
  have b36 : ¬ v 36 := u4x3 h.g3.c255 (neg2 b3) (neg2 b8) (neg2 b33)
  exact u5x5 h.g16.c2007 b36 b77 b78 b79 b40

theorem d15611 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ ¬ v 70 ∨ ¬ v 17 ∨ ¬ v 75 ∨ v 78 ∨ v 79 ∨ ¬ v 33 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b20 : v 20 := u9x0 (d15610 v h) b77 (neg2 b70) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3) (neg2 b17)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b16 : v 16 := u5x4 h.g11.c1194 b8 b77 b78 b79
  have b40 : v 40 := u5x4 h.g16.c2007 b36 b77 b78 b79
  exact u4x4 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b33) (neg2 b40)

theorem d15612 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b78 : ¬ v 78 := u8x0 (d15534 v h) (neg2 b80) b27 (neg2 b25) b19 (neg2 b3) b5 (neg2 b225)
  have b74 : ¬ v 74 := u5x0 (d15608 v h) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u5x0 (d15609 v h) (neg2 b25) (neg2 b3) (neg2 b6) (neg2 b225)
  exact u8x8 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)

theorem d15613 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 25 ∨ v 27 ∨ v 35 ∨ v 105 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b107 : ¬ v 107 := u3x0 h.g22.c3147 (neg2 b83) b35
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  exact u3x3 h.g22.c3138 (neg2 b106) (neg2 b78) b27

theorem d15614 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b33 : v 33 := u4x0 (d15585 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b33)
  have b80 : v 80 := u4x0 (d15600 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u4x0 (d15601 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b79 : ¬ v 79 := u7x0 (d15602 v h) b198 b234 b162 b27 b19 b5
  have b25 : ¬ v 25 := u4x0 (d15612 v h) (neg2 b3) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b115 : ¬ v 115 := u5x0 (d15613 v h) b25 b27 b35 b105
  have b114 : v 114 := u4x3 (d7938 v h) b113 b116 b115
  have b82 : v 82 := u2x1 h.g23.c3201 (neg2 b114)
  have b78 : ¬ v 78 := u3x1 h.g23.c3205 (neg2 b114) b25
  have b106 : ¬ v 106 := u3x0 h.g22.c3139 (neg2 b82) b35
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u4x1 (d12746 v h) b106 b109 b110
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  exact u8x8 (d15611 v h) b77 (neg2 b70) (neg2 b17) (neg2 b75) b78 b79 (neg2 b33) (neg2 b3)

theorem d15615 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 33 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b11 : v 11 := u3x2 h.g46.c6550 (neg2 b275) (neg2 b212)
  have b343 : ¬ v 343 := u3x0 h.g52.c7113 (neg2 b208) b29
  have b271 : ¬ v 271 := u3x0 h.g45.c6516 (neg2 b208) b29
  have b269 : v 269 := u4x0 h.g46.c6528 b270 b271 b272
  have b132 : v 132 := u2x1 h.g45.c6496 (neg2 b269)
  have b122 : ¬ v 122 := u3x1 h.g45.c6498 (neg2 b269) b26
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b28 : ¬ v 28 := u4x2 h.g0.c76 (neg2 b7) (neg2 b11) (neg2 b30)
  have b341 : ¬ v 341 := u3x0 h.g52.c7096 (neg2 b132) b28
  have b344 : v 344 := u5x4 h.g52.c7124 (neg2 b79) b341 b342 b343
  have b230 : ¬ v 230 := u3x1 h.g52.c7118 (neg2 b344) b26
  have b46 : v 46 := u5x2 h.g41.c5525 b12 b122 (neg2 b212) b230
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b44 : ¬ v 44 := u4x2 h.g1.c132 (neg2 b7) (neg2 b11) (neg2 b46)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b34 : v 34 := u6x2 (d10206 v h) (neg2 b225) b41 b33 b3 b122
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b4 : v 4 := u3x2 h.g48.c6812 (neg2 b307) (neg2 b194)
  have b2 : v 2 := u3x2 h.g46.c6547 (neg2 b275) (neg2 b194)
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b235 : ¬ v 235 := u5x4 h.g36.c4671 b5 b35 b153 b51
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  exact u5x5 h.g39.c5088 b20 b36 b44 b199 b235

theorem d15616 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b18 : ¬ v 18 := u7x0 (d15615 v h) b33 (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b26 : v 26 := u5x0 h.g14.c1674 b29 b30 (neg2 b79) b72
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  exact u3x3 h.g45.c6485 (neg2 b267) (neg2 b216) b23

theorem d15617 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ v 20 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b23 : v 23 := u5x3 h.g13.c1469 b20 (neg2 b73) b78 b80
  have b109 : ¬ v 109 := u3x0 h.g22.c3163 (neg2 b73) b20
  have b39 : ¬ v 39 := u4x3 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33)
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b72 : ¬ v 72 := u4x0 (d15179 v h) (neg2 b111) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b38 : v 38 := u5x2 h.g15.c1867 b34 b69 b39 b72
  exact u4x4 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33) (neg2 b38)

theorem d15618 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 234 ∨ v 198 ∨ v 162 ∨ v 57 ∨ v 26 ∨ v 160 ∨ v 196 ∨ v 35 ∨ ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b57 : ¬ v 57 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b30 : v 30 := u7x4 (d11038 v h) (neg2 b115) b26 b57 (neg2 b225) b221 b3
  have b161 : ¬ v 161 := u3x0 h.g26.c3512 (neg2 b83) b35
  have b197 : ¬ v 197 := u3x0 h.g28.c3744 (neg2 b83) b35
  have b233 : ¬ v 233 := u3x0 h.g31.c3976 (neg2 b83) b35
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u11x11 (d12851 v h) b5 b233 b196 b22 b197 b161 b198 b234 b162 b160 b38

theorem d15619 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 74 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u6x0 (d15616 v h) (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b76 : v 76 := u6x2 (d11058 v h) b3 (neg2 b27) b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b115 : ¬ v 115 := u13x0 (d15618 v h) b234 b198 b162 b57 b26 b160 b196 b35 (neg2 b33) (neg2 b25) (neg2 b6) (neg2 b225)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b224 : ¬ v 224 := u2x0 h.g30.c3913 b96
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  exact u3x3 h.g30.c3907 (neg2 b223) (neg2 b71) b3

theorem d15620 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 18 ∨ v 35 ∨ ¬ v 33 ∨ v 80 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b83 : v 83 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b37 : v 37 := u5x1 h.g17.c2062 b36 b78 (neg2 b83) b80
  have b111 : ¬ v 111 := u3x0 h.g22.c3180 (neg2 b83) b36
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b33) (neg2 b37)
  have b109 : v 109 := u4x0 h.g23.c3192 b110 b111 b112
  have b7 : v 7 := u2x1 (d7936 v h) (neg2 b109)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : ¬ v 194 := u6x0 (d11051 v h) b274 b2 b34 b1 b153
  have b189 : ¬ v 189 := u4x2 (d7787 v h) b1 b276 b274
  have b199 : ¬ v 199 := u5x0 (d14561 v h) b35 b5 b274 b153
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b235 : ¬ v 235 := u5x4 h.g36.c4665 b5 b35 b153 b189
  have b45 : v 45 := u5x2 h.g40.c5278 b21 b127 b199 b235
  exact u4x4 h.g7.c620 (neg2 b33) (neg2 b37) (neg2 b41) (neg2 b45)

theorem d15621 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u6x0 (d15616 v h) (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b73 : v 73 := u7x0 (d15619 v h) (neg2 b74) (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b20 : v 20 := u9x1 (d15617 v h) (neg2 b73) (neg2 b18) (neg2 b33) (neg2 b79) b80 (neg2 b25) b3 (neg2 b225)
  have b83 : ¬ v 83 := u9x0 (d15620 v h) (neg2 b20) b78 (neg2 b18) b35 (neg2 b33) b80 (neg2 b6) (neg2 b225)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b173 : ¬ v 173 := u3x0 h.g27.c3585 (neg2 b73) b22
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b210 : ¬ v 210 := u3x0 h.g29.c3824 (neg2 b71) b12
  have b246 : ¬ v 246 := u3x0 h.g32.c4056 (neg2 b71) b12
  have b174 : ¬ v 174 := u3x0 h.g27.c3592 (neg2 b71) b12
  exact u10x10 (d11346 v h) (neg2 b84) b173 b209 b210 b174 b246 b305 b245 (neg2 b70) b38

theorem d15624 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 75 ∨ ¬ v 33 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 158 ∨ v 336 ∨ v 333 ∨ v 69 ∨ v 265 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b71 : v 71 := u7x1 (d15246 v h) (neg2 b33) b72 b69 (neg2 b26) (neg2 b25) (neg2 b17)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b73 : ¬ v 73 := u6x5 (d12310 v h) b18 b157 (neg2 b75) b155 (neg2 b158)
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  have b39 : v 39 := u5x3 h.g16.c1949 b35 b73 b38 (neg2 b84)
  have b23 : v 23 := u3x2 h.g45.c6485 (neg2 b267) (neg2 b216)
  exact u4x4 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d15625 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u6x0 (d15616 v h) (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b74 : ¬ v 74 := u7x0 (d15621 v h) (neg2 b79) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b26 : ¬ v 26 := u14x0 (d15624 v h) b72 (neg2 b84) (neg2 b75) (neg2 b33) (neg2 b25) (neg2 b27) (neg2 b158) b336 b333 b69 b265 (neg2 b6) (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b18 : v 18 := u5x0 h.g12.c1376 b69 b22 (neg2 b75) b72
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b71 : v 71 := u5x3 h.g15.c1861 b34 b69 b38 b72
  have b39 : v 39 := u5x3 h.g15.c1868 b34 b69 b38 (neg2 b84)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b334 : v 334 := u5x1 (d11164 v h) (neg2 b225) (neg2 b71) b3 b12
  have b23 : ¬ v 23 := u4x1 h.g4.c398 (neg2 b17) (neg2 b33) (neg2 b39)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b180 : v 180 := u2x1 h.g51.c7034 (neg2 b334)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  exact u3x3 h.g45.c6477 (neg2 b266) (neg2 b180) b23

theorem d15626 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 18 ∨ v 33 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b21 : v 21 := u5x1 h.g13.c1490 b20 b78 b79 b80
  have b71 : ¬ v 71 := u7x0 (d15186 v h) b110 b111 b20 b3 (neg2 b25) (neg2 b225)
  have b4 : ¬ v 4 := u4x0 h.g2.c206 (neg2 b10) (neg2 b18) (neg2 b21)
  have b41 : ¬ v 41 := u8x5 (d15197 v h) b71 b72 (neg2 b77) b26 b69 (neg2 b25) (neg2 b17)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  exact u3x3 h.g48.c6812 (neg2 b307) (neg2 b194) b4

theorem d15627 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ v 33 ∨ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b20 : v 20 := u8x0 (d15626 v h) (neg2 b18) b33 b79 b80 (neg2 b25) b3 (neg2 b225)
  have b71 : ¬ v 71 := u6x0 (d15204 v h) b79 b78 (neg2 b20) b3 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b41 : ¬ v 41 := u8x5 (d15197 v h) b71 b72 (neg2 b77) b26 b69 (neg2 b25) (neg2 b17)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u3x3 h.g46.c6547 (neg2 b275) (neg2 b194) b2

theorem d15628 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 46 ∨ ¬ v 41 ∨ ¬ v 267 ∨ v 18 ∨ v 72 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 158 ∨ v 336 ∨ v 333 ∨ v 69 ∨ ¬ v 6 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b334 : ¬ v 334 := u3x0 h.g51.c7036 (neg2 b158) b4
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b335 : v 335 := u5x3 h.g51.c7058 (neg2 b71) b333 b334 b336
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b216 : v 216 := u2x1 h.g51.c7042 (neg2 b335)
  exact u3x3 h.g45.c6485 (neg2 b267) (neg2 b216) b23

theorem d15629 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 71 ∨ v 78 ∨ ¬ v 41 ∨ ¬ v 267 ∨ v 79 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b204 : ¬ v 204 := u3x1 h.g45.c6482 (neg2 b267) b20
  exact u9x9 (d15169 v h) (neg2 b71) b204 b79 b78 b20 b3 (neg2 b41) (neg2 b25) (neg2 b225)

theorem d15630 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 78 ∨ ¬ v 225 ∨ ¬ v 41 ∨ ¬ v 267 ∨ v 79 ∨ ¬ v 25 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b20 : v 20 := u9x0 (d15629 v h) (neg2 b71) b78 (neg2 b41) (neg2 b267) b79 (neg2 b25) b3 (neg2 b225)
  exact u6x6 (d15204 v h) (neg2 b71) b79 b78 (neg2 b20) b3 (neg2 b225)

theorem d15631 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u6x0 (d15625 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b18 : ¬ v 18 := u7x0 (d15627 v h) b33 b79 b80 (neg2 b25) b3 (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b26 : ¬ v 26 := u14x0 (d15628 v h) b46 (neg2 b41) (neg2 b267) b18 b72 (neg2 b25) (neg2 b27) (neg2 b158) b336 b333 b69 (neg2 b6) (neg2 b17)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  exact u8x8 (d15630 v h) (neg2 b71) b78 (neg2 b225) (neg2 b41) (neg2 b267) b79 (neg2 b25) b3

theorem d15632 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 35 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b72 : v 72 := u14x5 (d15628 v h) (neg2 b26) b46 (neg2 b41) (neg2 b267) b18 (neg2 b25) (neg2 b27) (neg2 b158) b336 b333 b69 (neg2 b6) (neg2 b17)
  exact u3x3 h.g23.c3219 (neg2 b116) (neg2 b72) b3

theorem d15633 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : ¬ v 20 := fun z => rejected (Or.inl z)
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u6x0 (d15631 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u6x0 (d15632 v h) b35 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u6x0 (d15625 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b73 : ¬ v 73 := u5x1 h.g13.c1472 b20 (neg2 b74) b79 b80
  have b71 : ¬ v 71 := u7x0 (d15186 v h) b110 b111 b20 b3 (neg2 b25) (neg2 b225)
  have b76 : v 76 := u6x2 (d11058 v h) b3 (neg2 b27) b73 (neg2 b25) (neg2 b33)
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b162 : ¬ v 162 := u3x0 h.g26.c3518 (neg2 b76) b19
  have b198 : ¬ v 198 := u3x0 h.g29.c3750 (neg2 b76) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b30 : v 30 := u8x6 (d12222 v h) (neg2 b18) b71 b3 (neg2 b33) (neg2 b17) b57 (neg2 b25)
  have b115 : ¬ v 115 := u13x0 (d15618 v h) b234 b198 b162 b57 b26 b160 b196 b35 (neg2 b33) (neg2 b25) (neg2 b6) (neg2 b225)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : ¬ v 84 := u5x4 h.g15.c1862 b34 b69 b38 b71
  exact u2x2 h.g23.c3217 (neg2 b116) b84

theorem d15634 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b79 : ¬ v 79 := u6x0 (d15625 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b33 : v 33 := u6x0 (d15631 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u6x0 (d15632 v h) b35 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b7 : v 7 := u4x3 (d7898 v h) b80 b78 b79
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b20 : v 20 := u7x0 (d15633 v h) (neg2 b74) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b41 : ¬ v 41 := u7x5 (d15192 v h) (neg2 b33) b79 b78 b80 (neg2 b20) (neg2 b17)
  have b2 : ¬ v 2 := u4x0 h.g0.c37 (neg2 b7) (neg2 b18) (neg2 b20)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  exact u6x6 (d11051 v h) (neg2 b194) b274 b2 b34 b1 b153

theorem d15635 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 78 ∨ v 79 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b20 : ¬ v 20 := u6x3 (d15204 v h) (neg2 b71) b79 b78 b3 (neg2 b225)
  exact u7x7 (d15186 v h) (neg2 b71) b110 b111 b20 b3 (neg2 b25) (neg2 b225)

theorem d15636 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u6x0 (d15625 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u6x0 (d15631 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u6x0 (d15632 v h) b35 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b74 : ¬ v 74 := u6x0 (d15634 v h) b80 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b18 : v 18 := u7x1 (d12372 v h) b72 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1644 b26 (neg2 b77) b71 b72
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  exact u5x5 h.g15.c1862 b34 b69 b38 b71 (neg2 b84)

theorem d15637 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b80 : v 80 := u5x0 (d15636 v h) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u6x0 (d15616 v h) (neg2 b79) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u6x0 (d15632 v h) b35 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1621 b26 b69 (neg2 b79) (neg2 b80)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b235 : ¬ v 235 := u5x4 h.g36.c4665 b5 b35 b153 b189
  have b59 : v 59 := u5x4 h.g36.c4666 b5 b35 b153 b189
  have b46 : v 46 := u5x2 h.g42.c5660 b22 b38 (neg2 b212) b235
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b58 : v 58 := u5x3 (d13376 v h) b57 b3 b41 (neg2 b158)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  exact u3x3 h.g48.c6812 (neg2 b307) (neg2 b194) b4

theorem d15638 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 72 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b336 : ¬ v 336 := u3x0 h.g51.c7051 (neg2 b225) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  exact u14x14 (d15628 v h) (neg2 b26) b46 (neg2 b41) (neg2 b267) b18 b72 (neg2 b25) (neg2 b27) (neg2 b158) b336 b333 b69 (neg2 b6) (neg2 b17)

theorem d15639 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b79 : ¬ v 79 := u5x0 (d15637 v h) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u5x0 (d15636 v h) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b26 : ¬ v 26 := u6x0 (d15638 v h) b72 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b18 : v 18 := u7x1 (d12372 v h) b72 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b41 : ¬ v 41 := u8x0 (d12365 v h) (neg2 b18) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d15640 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b80 : v 80 := u5x0 (d15636 v h) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u5x0 (d15637 v h) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u5x0 (d15639 v h) (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b35 : ¬ v 35 := u4x3 h.g6.c506 (neg2 b25) (neg2 b27) (neg2 b33)
  have b26 : ¬ v 26 := u6x0 (d15632 v h) b35 (neg2 b25) (neg2 b27) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b176 : ¬ v 176 := u4x0 (d11793 v h) b22 b265 b12
  have b306 : ¬ v 306 := u2x0 h.g48.c6802 b176
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b189 : ¬ v 189 := u3x1 h.g48.c6811 (neg2 b307) b3
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b235 : ¬ v 235 := u5x4 h.g36.c4665 b5 b35 b153 b189
  have b59 : v 59 := u5x4 h.g36.c4666 b5 b35 b153 b189
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b46 : v 46 := u5x2 h.g42.c5660 b22 b38 (neg2 b212) b235
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b18 : v 18 := u3x2 h.g45.c6473 (neg2 b266) (neg2 b158)
  have b41 : ¬ v 41 := u4x2 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b46)
  have b58 : v 58 := u5x3 (d13376 v h) b57 b3 b41 (neg2 b158)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b4 : ¬ v 4 := u4x0 h.g4.c344 (neg2 b6) (neg2 b58) (neg2 b59)
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  exact u5x5 (d11181 v h) b4 (neg2 b72) (neg2 b194) b3 b12

theorem d15641 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u4x0 (d15640 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1584 b25 (neg2 b78) (neg2 b79) b68
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b208 : ¬ v 208 := u3x1 h.g48.c6815 (neg2 b307) b10
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15642 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : ¬ v 25 := u4x0 (d15640 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b33 : v 33 := u3x2 h.g31.c3918 (neg2 b224) (neg2 b84)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b78 : ¬ v 78 := u5x0 (d15641 v h) (neg2 b79) (neg2 b27) (neg2 b6) (neg2 b225)
  have b20 : ¬ v 20 := u8x0 (d14844 v h) (neg2 b57) (neg2 b33) (neg2 b96) b80 b78 b77 (neg2 b17)
  have b23 : ¬ v 23 := u8x0 (d14845 v h) (neg2 b57) (neg2 b33) (neg2 b96) (neg2 b84) b78 b77 (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d15643 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b79 : ¬ v 79 := u4x0 (d15642 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u4x0 (d15640 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b29 : ¬ v 29 := u4x3 h.g2.c239 (neg2 b6) (neg2 b10) (neg2 b27)
  have b78 : ¬ v 78 := u5x2 h.g14.c1581 b25 b29 b67 b68
  have b66 : v 66 := u5x2 h.g13.c1572 b25 b29 b67 b68
  have b80 : v 80 := u4x3 h.g13.c1517 b77 b78 b79
  have b106 : ¬ v 106 := u3x0 h.g22.c3136 (neg2 b66) b5
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b115 : v 115 := u4x2 (d8280 v h) b1 b116 (neg2 b66)
  have b83 : ¬ v 83 := u8x0 (d15259 v h) b68 (neg2 b10) b33 b224 (neg2 b107) (neg2 b6) (neg2 b225)
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d15644 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 41 ∨ v 80 ∨ ¬ v 33 ∨ v 79 ∨ v 77 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  exact u4x4 h.g7.c619 (neg2 b33) (neg2 b36) (neg2 b41) (neg2 b44)

theorem d15645 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 80 ∨ ¬ v 17 ∨ ¬ v 33 ∨ v 79 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b22 : ¬ v 22 := u7x0 (d15644 v h) (neg2 b41) b80 (neg2 b33) b79 b77 (neg2 b17)
  have b20 : v 20 := u5x0 h.g13.c1454 b77 b22 b79 b80
  have b46 : v 46 := u7x1 (d14936 v h) b79 b22 (neg2 b41) b80 b77 (neg2 b17)
  have b36 : ¬ v 36 := u4x3 h.g4.c395 (neg2 b17) (neg2 b20) (neg2 b33)
  have b38 : ¬ v 38 := u4x1 h.g7.c621 (neg2 b33) (neg2 b41) (neg2 b46)
  exact u5x5 h.g17.c2023 b36 b77 b38 b79 b80

theorem d15646 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d15643 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15642 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u4x0 (d15640 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b194 : ¬ v 194 := u3x1 h.g48.c6812 (neg2 b307) b4
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  exact u6x6 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b79 b77

theorem d15647 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b25 : ¬ v 25 := u4x0 (d15640 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15646 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : ¬ v 67 := u4x3 (d7748 v h) b1 b116 b114
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b208 : ¬ v 208 := u3x1 h.g48.c6815 (neg2 b307) b10
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  exact u2x2 h.g46.c6545 (neg2 b275) b208

theorem d15648 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b25 : ¬ v 25 := u4x0 (d15640 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b79 : ¬ v 79 := u4x0 (d15642 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b33 : v 33 := u4x0 (d15643 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15646 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b78 : ¬ v 78 := u4x0 (d15647 v h) (neg2 b27) (neg2 b6) (neg2 b225)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : v 112 := u4x3 h.g23.c3192 b109 b110 b111
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b107 : v 107 := u2x1 (d7536 v h) (neg2 b112)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  exact u3x3 h.g22.c3150 (neg2 b107) (neg2 b95) b59

theorem d15649 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b123 : ¬ v 123 := u2x0 (d7940 v h) b5
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b35 : ¬ v 35 := u7x6 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33
  have b19 : ¬ v 19 := u3x2 (d8738 v h) b35 b5
  have b82 : ¬ v 82 := u3x1 h.g22.c3139 (neg2 b106) b35
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b84 : ¬ v 84 := u7x0 (d12483 v h) b35 b197 b161 b160 b196 b5
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : ¬ v 223 := u3x0 h.g30.c3910 (neg2 b83) b33
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b41 : ¬ v 41 := u8x6 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b71 b69 (neg2 b25)
  exact u10x10 (d15209 v h) (neg2 b224) b156 b33 b155 b124 b160 b125 b161 b123 b41

theorem d15650 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 42 ∨ ¬ v 41 ∨ v 34 ∨ v 26 ∨ v 155 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 27 ∨ v 3 ∨ v 265 ∨ v 159 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : v 77 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b154 : ¬ v 154 := u3x0 h.g25.c3462 (neg2 b77) b26
  have b46 : ¬ v 46 := u7x0 (d15139 v h) (neg2 b79) b27 (neg2 b77) (neg2 b41) (neg2 b25) (neg2 b17)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b71 : v 71 := u5x3 h.g17.c2187 b42 b69 b46 (neg2 b88)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  exact u4x4 (d7938 v h) b113 b116 b115 b114

theorem d15651 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 80 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b33 : v 33 := u5x0 (d15649 v h) (neg2 b79) (neg2 b25) (neg2 b6) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b77 : ¬ v 77 := u13x0 (d15650 v h) b42 (neg2 b41) b34 b26 b155 (neg2 b79) (neg2 b25) b27 b3 b265 b159 (neg2 b17)
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b111 : v 111 := u4x2 h.g23.c3192 b109 b110 b112
  have b72 : ¬ v 72 := u4x0 (d15179 v h) (neg2 b111) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b20 : ¬ v 20 := u6x3 (d15206 v h) (neg2 b71) b77 b78 b3 (neg2 b225)
  have b39 : v 39 := u5x3 h.g15.c1867 b34 b69 b38 b72
  have b23 : v 23 := u5x3 h.g13.c1442 b20 b77 b78 b80
  exact u4x4 h.g4.c398 (neg2 b17) (neg2 b23) (neg2 b33) (neg2 b39)

theorem d15652 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 34 ∨ v 156 ∨ v 26 ∨ ¬ v 18 ∨ v 155 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : ¬ v 41 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b58 : v 58 := u5x4 h.g36.c4596 b26 b34 (neg2 b158) (neg2 b194)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b224 : ¬ v 224 := u3x0 h.g31.c3919 (neg2 b88) b41
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  exact u2x2 h.g30.c3905 (neg2 b223) b95

theorem d15653 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b159 : ¬ v 159 := u2x0 (d7947 v h) b5
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 (d13133 v h) (neg2 b106) b101
  have b196 : ¬ v 196 := u4x0 (d13129 v h) (neg2 b106) (neg2 b74) b101
  have b18 : v 18 := u3x0 (d12722 v h) b101 (neg2 b74)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b33 : v 33 := u5x0 (d15649 v h) (neg2 b79) (neg2 b25) (neg2 b6) (neg2 b225)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b41 : v 41 := u8x0 (d15652 v h) b34 b156 b26 (neg2 b18) b155 b3 (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b80 : v 80 := u6x1 (d15651 v h) (neg2 b41) (neg2 b79) (neg2 b25) (neg2 b6) (neg2 b225)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  exact u4x4 h.g36.c4609 b127 b163 b199 b235

theorem d15654 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 33 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  have b223 : ¬ v 223 := u3x0 h.g30.c3907 (neg2 b71) b3
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d15655 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 33 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b26 : v 26 := u5x0 h.g14.c1617 b69 b30 b71 b72
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  exact u4x4 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41) (neg2 b42)

theorem d15656 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b18 : v 18 := u5x0 (d15655 v h) b33 (neg2 b25) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1617 b26 b69 b71 b72
  have b41 : ¬ v 41 := u8x0 (d12365 v h) (neg2 b18) (neg2 b30) b71 b72 b69 (neg2 b17) (neg2 b25)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d15657 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u4x0 (d15656 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15653 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b307 : v 307 := u4x1 (d14555 v h) (neg2 b225) b275 b3
  have b77 : v 77 := u6x5 (d15645 v h) (neg2 b41) b80 (neg2 b17) (neg2 b33) b79
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b62 : v 62 := u5x4 h.g42.c5743 b30 b38 b46 (neg2 b212)
  have b374 : ¬ v 374 := u3x0 h.g55.c7371 (neg2 b212) b38
  have b290 : ¬ v 290 := u3x0 h.g47.c6674 (neg2 b212) b38
  have b346 : ¬ v 346 := u3x0 h.g52.c7139 (neg2 b212) b38
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b115 : ¬ v 115 := u9x0 (d12224 v h) (neg2 b225) b38 b222 b3 (neg2 b41) (neg2 b33) b57 (neg2 b25)
  have b12 : v 12 := u5x0 h.g42.c5576 b38 b46 b194 b230
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b19 : ¬ v 19 := u4x2 h.g2.c212 (neg2 b6) (neg2 b12) (neg2 b22)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b78 : ¬ v 78 := u9x0 (d15570 v h) (neg2 b2) b74 b160 (neg2 b77) b101 b27 b19 b5
  have b71 : v 71 := u5x3 h.g15.c1862 b34 b69 b38 (neg2 b84)
  exact u6x6 (d15635 v h) (neg2 b71) b78 b79 (neg2 b25) b3 (neg2 b225)

theorem d15658 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 26 ∨ v 80 ∨ ¬ v 33 ∨ v 79 ∨ ¬ v 25 ∨ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b77 : v 77 := u4x0 h.g13.c1517 b78 b79 b80
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b72 : v 72 := u8x1 (d15197 v h) b71 (neg2 b77) b26 b69 (neg2 b41) (neg2 b25) (neg2 b17)
  have b20 : ¬ v 20 := u7x4 (d15192 v h) (neg2 b33) b79 b78 b80 (neg2 b41) (neg2 b17)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b224 : ¬ v 224 := u3x0 h.g30.c3915 (neg2 b72) b3
  have b73 : ¬ v 73 := u5x1 h.g13.c1463 b20 b78 b79 b80
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b57 : ¬ v 57 := u4x0 (d11564 v h) b73 (neg2 b33) (neg2 b25)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  exact u2x2 h.g30.c3905 (neg2 b223) b95

theorem d15659 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 194 ∨ ¬ v 158 ∨ v 265 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : ¬ v 267 := u3x0 h.g45.c6481 (neg2 b194) b18
  exact u3x3 (d8057 v h) b266 b267 b265

theorem d15660 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u4x0 (d15656 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15653 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u5x0 (d15657 v h) b80 (neg2 b25) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b41 : ¬ v 41 := u8x0 (d15658 v h) b26 b80 (neg2 b33) b79 (neg2 b25) b3 (neg2 b225)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b18 : v 18 := u4x0 (d15659 v h) (neg2 b194) (neg2 b158) b265
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b58 : v 58 := u5x4 h.g36.c4596 b26 b34 (neg2 b158) (neg2 b194)
  have b57 : ¬ v 57 := u4x2 h.g5.c477 (neg2 b17) (neg2 b18) (neg2 b58)
  have b30 : v 30 := u8x6 (d12228 v h) (neg2 b17) b3 (neg2 b18) (neg2 b33) (neg2 b49) b57 (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b56 : v 56 := u5x4 h.g19.c2513 b50 b69 b54 b71
  exact u4x4 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49) (neg2 b56)

theorem d15661 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b33 : v 33 := u4x0 (d15656 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b34 : ¬ v 34 := u4x3 h.g6.c505 (neg2 b25) (neg2 b26) (neg2 b33)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b41 : v 41 := u4x3 (d7985 v h) (neg2 b225) b3 b194
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b307 : v 307 := u4x1 (d14555 v h) (neg2 b225) b275 b3
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b22 : v 22 := u3x2 h.g45.c6484 (neg2 b267) (neg2 b212)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b38 : ¬ v 38 := u4x3 h.g4.c397 (neg2 b17) (neg2 b22) (neg2 b33)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b62 : v 62 := u5x4 h.g42.c5743 b30 b38 b46 (neg2 b212)
  have b374 : ¬ v 374 := u3x0 h.g55.c7371 (neg2 b212) b38
  have b290 : ¬ v 290 := u3x0 h.g47.c6674 (neg2 b212) b38
  have b346 : ¬ v 346 := u3x0 h.g52.c7139 (neg2 b212) b38
  have b57 : ¬ v 57 := u4x2 h.g5.c481 (neg2 b17) (neg2 b22) (neg2 b62)
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b115 : ¬ v 115 := u9x0 (d12224 v h) (neg2 b225) b38 b222 b3 (neg2 b41) (neg2 b33) b57 (neg2 b25)
  have b12 : v 12 := u5x0 h.g42.c5576 b38 b46 b194 b230
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b68 : ¬ v 68 := u4x1 (d8545 v h) b1 b114 b115
  have b59 : ¬ v 59 := u4x2 h.g4.c352 (neg2 b6) (neg2 b12) (neg2 b62)
  have b61 : ¬ v 61 := u4x2 h.g4.c359 (neg2 b10) (neg2 b12) (neg2 b62)
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b94 : ¬ v 94 := u5x2 h.g20.c2800 b57 b61 b67 b68
  exact u4x4 h.g20.c2736 b93 b94 b95 b96

theorem d15662 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b33 : v 33 := u4x0 (d15656 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d15661 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b80 : v 80 := u4x0 (d15660 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15653 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b72 : v 72 := u7x1 (d11198 v h) b71 (neg2 b41) b69 b38 (neg2 b25) (neg2 b33)
  have b116 : ¬ v 116 := u3x0 h.g23.c3219 (neg2 b72) b3
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b57 : v 57 := u9x7 (d12224 v h) (neg2 b115) (neg2 b225) b38 b222 b3 (neg2 b41) (neg2 b33) (neg2 b25)
  have b62 : ¬ v 62 := u4x3 h.g7.c593 (neg2 b25) (neg2 b30) (neg2 b57)
  have b212 : ¬ v 212 := u5x3 h.g42.c5662 b22 b38 b46 b62
  have b199 : v 199 := u5x3 h.g42.c5605 b22 b127 b46 b62
  have b307 : ¬ v 307 := u2x0 h.g48.c6810 b212
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  exact u4x4 (d14555 v h) (neg2 b225) b307 b275 b3

theorem d15663 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15653 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b33 : v 33 := u4x0 (d15656 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u4x0 (d15660 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b26 : ¬ v 26 := u4x0 (d15661 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b71 : ¬ v 71 := u6x0 (d15635 v h) b78 b79 (neg2 b25) b3 (neg2 b225)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b38 : ¬ v 38 := u4x3 h.g6.c509 (neg2 b25) (neg2 b30) (neg2 b33)
  have b41 : ¬ v 41 := u4x0 (d15662 v h) (neg2 b25) (neg2 b6) (neg2 b225)
  have b49 : v 49 := u4x2 (d7991 v h) (neg2 b225) b3 b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b54 : ¬ v 54 := u4x3 h.g6.c565 (neg2 b25) (neg2 b30) (neg2 b49)
  have b18 : v 18 := u4x0 (d15659 v h) (neg2 b194) (neg2 b158) b265
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b50 : ¬ v 50 := u4x3 h.g5.c449 (neg2 b17) (neg2 b18) (neg2 b49)
  have b40 : v 40 := u5x4 h.g15.c1863 b34 b69 b38 b71
  have b56 : v 56 := u5x4 h.g19.c2513 b50 b69 b54 b71
  exact u4x4 h.g7.c651 (neg2 b33) (neg2 b40) (neg2 b49) (neg2 b56)

theorem d15664 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g31.c3918 (neg2 b224) (neg2 b84) b33

theorem d15665 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 80 ∨ ¬ v 41 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b79 : ¬ v 79 := u4x0 (d15664 v h) b33 (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b272 : ¬ v 272 := u3x0 h.g46.c6521 (neg2 b225) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b7 : ¬ v 7 := u4x1 h.g1.c121 (neg2 b2) (neg2 b42) (neg2 b44)
  have b274 : v 274 := u4x3 (d8250 v h) b1 (neg2 b225) b275
  have b270 : v 270 := u4x1 h.g46.c6528 b269 b271 b272
  have b168 : ¬ v 168 := u3x1 h.g46.c6541 (neg2 b274) b7
  exact u2x2 h.g45.c6504 (neg2 b270) b168

theorem d15666 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 41 ∨ ¬ v 26 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b79 : ¬ v 79 := u4x0 (d15664 v h) b33 (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b71 : ¬ v 71 := u4x0 (d15654 v h) b33 b3 (neg2 b225)
  have b72 : ¬ v 72 := u4x0 (d15193 v h) b33 b3 (neg2 b225)
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b316 : ¬ v 316 := u3x0 h.g49.c6885 (neg2 b225) b25
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b269 : ¬ v 269 := u2x0 (d8058 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b18 : v 18 := u6x0 (d15665 v h) b80 (neg2 b41) b33 (neg2 b6) (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b22 : ¬ v 22 := u4x1 h.g5.c425 (neg2 b17) (neg2 b41) (neg2 b46)
  have b267 : ¬ v 267 := u3x0 h.g45.c6484 (neg2 b212) b22
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b271 : v 271 := u5x1 (d12977 v h) b267 b269 b265 b27
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b314 : ¬ v 314 := u3x0 h.g49.c6871 (neg2 b163) b27
  have b315 : ¬ v 315 := u3x0 h.g49.c6880 (neg2 b204) b28
  exact u5x5 h.g49.c6892 (neg2 b78) b313 b314 b315 b316

theorem d15667 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  exact u3x3 h.g30.c3910 (neg2 b223) (neg2 b83) b33

theorem d15668 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 33 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b67 : ¬ v 67 := u5x0 (d15299 v h) b222 b114 b33 (neg2 b225)
  have b68 : ¬ v 68 := u5x0 (d14709 v h) b222 b114 b33 (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15664 v h) b33 (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u4x0 (d15667 v h) b33 (neg2 b6) (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b29 : v 29 := u5x1 h.g14.c1581 b25 (neg2 b78) b67 b68
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b41 : ¬ v 41 := u6x1 (d15666 v h) b80 (neg2 b26) b33 (neg2 b6) (neg2 b225)
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  exact u4x4 (d9411 v h) b3 b306 b307 b308

theorem d15669 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b79 : ¬ v 79 := u4x0 (d15664 v h) b33 (neg2 b6) (neg2 b225)
  have b80 : ¬ v 80 := u4x0 (d15667 v h) b33 (neg2 b6) (neg2 b225)
  have b78 : v 78 := u4x1 h.g13.c1517 b77 b79 b80
  have b26 : ¬ v 26 := u4x0 (d15668 v h) b33 (neg2 b6) (neg2 b225)
  exact u3x3 (d12742 v h) b26 b101 (neg2 b78)

theorem d15670 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 80 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b33 : v 33 := u3x0 (d15669 v h) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b223 : ¬ v 223 := u3x0 h.g30.c3909 (neg2 b79) b25
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b116 : v 116 := u4x1 (d7938 v h) b113 b115 b114
  have b224 : v 224 := u5x4 h.g31.c3921 (neg2 b225) b221 b222 b223
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b96 : v 96 := u2x1 h.g30.c3913 (neg2 b224)
  have b57 : v 57 := u3x2 h.g23.c3224 (neg2 b116) (neg2 b96)
  have b20 : ¬ v 20 := u8x0 (d14844 v h) (neg2 b57) (neg2 b33) (neg2 b96) b80 b78 b77 (neg2 b17)
  have b23 : ¬ v 23 := u8x0 (d14845 v h) (neg2 b57) (neg2 b33) (neg2 b96) (neg2 b84) b78 b77 (neg2 b17)
  exact u5x5 h.g13.c1442 b20 b77 b78 b23 b80

theorem d15671 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b33 : v 33 := u3x0 (d15669 v h) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b308 : ¬ v 308 := u3x0 h.g48.c6819 (neg2 b225) b3
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b79 : ¬ v 79 := u4x0 (d15670 v h) b80 (neg2 b6) (neg2 b225)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b41 : ¬ v 41 := u6x0 (d15645 v h) b80 (neg2 b17) (neg2 b33) b79 b77
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b204 : v 204 := u4x0 (d8039 v h) b25 (neg2 b225) b41
  have b194 : v 194 := u4x2 (d7985 v h) (neg2 b225) b3 b41
  have b44 : v 44 := u9x0 (d14880 v h) (neg2 b204) b378 b322 b350 b376 b348 b320 b85
  have b18 : v 18 := u4x0 (d15659 v h) (neg2 b194) (neg2 b158) b265
  have b43 : ¬ v 43 := u4x2 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b44)
  have b34 : ¬ v 34 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b33)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b306 : ¬ v 306 := u3x1 (d14562 v h) (neg2 b266) b261
  have b274 : ¬ v 274 := u3x0 h.g46.c6540 (neg2 b163) b5
  have b307 : v 307 := u4x2 (d9411 v h) b3 b306 b308
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b2 : v 2 := u6x2 (d11051 v h) (neg2 b194) b274 b34 b1 b153
  have b4 : v 4 := u3x2 h.g48.c6812 (neg2 b307) (neg2 b194)
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  exact u4x4 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4) (neg2 b8)

theorem d15672 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b221 : ¬ v 221 := u1x0 (d14335 v h) 
  have b113 : ¬ v 113 := u1x0 (d14332 v h) 
  have b5 : ¬ v 5 := u3x0 (d15465 v h) (neg2 b6) (neg2 b225)
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b3 : ¬ v 3 := u3x0 (d15614 v h) (neg2 b6) (neg2 b225)
  have b222 : ¬ v 222 := u2x1 (d12925 v h) b3
  have b114 : ¬ v 114 := u2x1 (d12928 v h) b3
  have b27 : ¬ v 27 := u3x0 (d15648 v h) (neg2 b6) (neg2 b225)
  have b25 : ¬ v 25 := u3x0 (d15663 v h) (neg2 b6) (neg2 b225)
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b109 : ¬ v 109 := u2x0 h.g22.c3160 b77
  have b33 : v 33 := u3x0 (d15669 v h) (neg2 b6) (neg2 b225)
  have b80 : v 80 := u3x0 (d15671 v h) (neg2 b6) (neg2 b225)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b224 : ¬ v 224 := u3x0 h.g30.c3917 (neg2 b80) b25
  have b115 : v 115 := u4x2 (d7938 v h) b113 b116 b114
  have b223 : v 223 := u5x3 h.g31.c3921 (neg2 b225) b221 b222 b224
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u5x3 (d15613 v h) (neg2 b115) b25 b27 b105
  have b95 : v 95 := u2x1 h.g30.c3905 (neg2 b223)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b57 : v 57 := u3x2 h.g23.c3216 (neg2 b115) (neg2 b95)
  have b59 : ¬ v 59 := u4x3 h.g8.c674 (neg2 b33) (neg2 b35) (neg2 b57)
  have b107 : ¬ v 107 := u3x0 h.g22.c3150 (neg2 b95) b59
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b110 : v 110 := u4x1 h.g23.c3192 b109 b111 b112
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  exact u2x2 h.g22.c3168 (neg2 b110) b78

theorem d15673 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 19 ∨ ¬ v 27 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b361 : ¬ v 361 := u3x0 h.g53.c7260 (neg2 b122) b4
  have b333 : ¬ v 333 := u3x0 h.g51.c7028 (neg2 b122) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b265 : ¬ v 265 := u3x0 h.g45.c6465 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b362 : ¬ v 362 := u3x0 h.g54.c7269 (neg2 b163) b6
  have b334 : ¬ v 334 := u3x0 h.g51.c7037 (neg2 b163) b6
  have b306 : ¬ v 306 := u3x0 h.g48.c6805 (neg2 b163) b6
  have b310 : ¬ v 310 := u3x0 h.g49.c6838 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b366 : ¬ v 366 := u3x0 h.g54.c7302 (neg2 b163) b19
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b340 : ¬ v 340 := u3x0 h.g51.c7086 (neg2 b235) b19
  have b368 : ¬ v 368 := u3x0 h.g54.c7318 (neg2 b235) b19
  have b312 : ¬ v 312 := u3x0 h.g49.c6854 (neg2 b235) b19
  have b336 : ¬ v 336 := u3x0 h.g51.c7053 (neg2 b235) b6
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b364 : ¬ v 364 := u3x0 h.g54.c7285 (neg2 b235) b6
  have b21 : v 21 := u12x0 (d9537 v h) b365 b309 b337 b310 b366 b338 b368 b340 b312 (neg2 b208) b5
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b307 : ¬ v 307 := u3x0 h.g48.c6815 (neg2 b208) b10
  have b363 : ¬ v 363 := u3x0 h.g54.c7279 (neg2 b208) b10
  have b335 : ¬ v 335 := u3x0 h.g51.c7047 (neg2 b208) b10
  have b70 : ¬ v 70 := u5x0 h.g49.c6826 b305 b306 b307 b308
  have b72 : ¬ v 72 := u5x0 h.g54.c7290 b361 b362 b363 b364
  have b71 : ¬ v 71 := u5x0 h.g51.c7058 b333 b334 b335 b336
  exact u5x5 h.g17.c2222 b42 b45 b70 b71 b72

theorem d15674 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 267 ∨ v 71 ∨ ¬ v 27 ∨ v 42 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b24 : v 24 := u5x4 h.g12.c1420 b18 b21 (neg2 b74) b71
  have b48 : v 48 := u5x4 h.g17.c2224 b42 b45 b70 b71
  exact u4x4 h.g5.c427 (neg2 b17) (neg2 b24) (neg2 b41) (neg2 b48)

theorem d15675 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 71 ∨ ¬ v 69 ∨ v 43 ∨ v 19 ∨ ¬ v 27 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b261 : ¬ v 261 := u10x0 (d15673 v h) b19 (neg2 b27) b42 b18 b4 (neg2 b26) (neg2 b41) (neg2 b3) (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b101 : ¬ v 101 := u10x0 (d15674 v h) (neg2 b267) b71 (neg2 b27) b42 b18 (neg2 b26) (neg2 b41) (neg2 b3) (neg2 b225)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b198 : v 198 := u7x2 (d11410 v h) b6 (neg2 b70) b19 b195 (neg2 b199) b105
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b88 : ¬ v 88 := u3x1 h.g29.c3753 (neg2 b198) b43
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  exact u5x5 h.g26.c3490 (neg2 b158) b154 b155 b156 b157

theorem d15676 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 69 ∨ ¬ v 158 ∨ v 43 ∨ v 19 ∨ ¬ v 27 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ v 123 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b101 : ¬ v 101 := u2x0 (d7932 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b88 : ¬ v 88 := u3x1 h.g24.c3288 (neg2 b126) b43
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d15677 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 43 ∨ v 19 ∨ ¬ v 27 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u10x0 (d15673 v h) b19 (neg2 b27) b42 b18 b4 (neg2 b26) (neg2 b41) (neg2 b3) (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b127 : ¬ v 127 := u11x0 (d15676 v h) (neg2 b69) (neg2 b158) b43 b19 (neg2 b27) b18 b4 (neg2 b26) b123 b6
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b71 : v 71 := u13x1 (d15675 v h) (neg2 b267) (neg2 b69) b43 b19 (neg2 b27) b42 b18 b4 (neg2 b26) (neg2 b41) (neg2 b3) (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3145 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b88 : v 88 := u8x0 (d11105 v h) b155 b265 b156 b161 b160 b159 b154
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d15678 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 198 ∨ ¬ v 199 ∨ ¬ v 70 ∨ v 19 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  exact u7x7 (d11410 v h) b6 (neg2 b70) b198 b19 b195 (neg2 b199) b105

theorem d15679 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 199 ∨ v 194 ∨ ¬ v 70 ∨ v 43 ∨ v 19 ∨ ¬ v 27 ∨ v 42 ∨ v 4 ∨ ¬ v 26 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b5 : v 5 := u6x0 (d15678 v h) b198 (neg2 b199) (neg2 b70) b19 b6
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b228 : v 228 := u5x3 h.g31.c3954 (neg2 b230) b226 b227 b229
  exact u3x3 h.g31.c3944 (neg2 b228) (neg2 b87) b42

theorem d15680 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 69 ∨ ¬ v 158 ∨ ¬ v 27 ∨ v 4 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b72 : ¬ v 72 := u11x0 (d15679 v h) (neg2 b199) b194 (neg2 b70) b43 b19 (neg2 b27) b42 b4 (neg2 b26) b6
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b195 : ¬ v 195 := u3x0 h.g28.c3726 (neg2 b73) b19
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  exact u3x3 h.g29.c3753 (neg2 b198) (neg2 b88) b43

theorem d15681 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b273 : ¬ v 273 := u1x0 (d14331 v h) 
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b261 : ¬ v 261 := u10x0 (d15673 v h) b19 (neg2 b27) b42 b18 b4 (neg2 b26) (neg2 b41) (neg2 b3) (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b306 : ¬ v 306 := u3x0 h.g48.c6804 (neg2 b158) b4
  have b69 : ¬ v 69 := u12x0 (d15677 v h) b43 b19 (neg2 b27) b42 b18 b4 (neg2 b26) (neg2 b41) (neg2 b3) b123 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b265 : v 265 := u9x0 (d15680 v h) b69 (neg2 b158) (neg2 b27) b4 (neg2 b26) (neg2 b41) (neg2 b25) (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b59 : v 59 := u5x4 h.g37.c4738 b6 (neg2 b127) b43 b194
  have b230 : v 230 := u5x4 h.g37.c4736 b6 (neg2 b127) b43 b194
  have b57 : ¬ v 57 := u4x2 h.g7.c590 (neg2 b25) (neg2 b27) (neg2 b59)
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b11 : v 11 := u6x1 (d10002 v h) (neg2 b230) b305 b4 b273 b2
  have b354 : ¬ v 354 := u2x0 (d8080 v h) b57
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b307 : v 307 := u5x3 h.g49.c6826 (neg2 b70) b305 b306 b308
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b356 : ¬ v 356 := u3x0 h.g53.c7222 (neg2 b212) b62
  have b384 : ¬ v 384 := u3x0 h.g56.c7454 (neg2 b212) b62
  have b95 : ¬ v 95 := u4x0 h.g53.c7224 b354 b355 b356
  exact u5x5 (d14069 v h) b57 b95 b384 b383 b94

theorem d15682 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 71 ∨ v 70 ∨ v 42 ∨ v 18 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  exact u4x4 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41) (neg2 b45)

theorem d15683 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 106 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b160 : v 160 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b19 : v 19 := u3x2 h.g26.c3502 (neg2 b160) (neg2 b74)
  have b43 : v 43 := u3x2 h.g22.c3140 (neg2 b106) (neg2 b86)
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d15684 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 163 ∨ ¬ v 122 ∨ v 161 ∨ v 107 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 41 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b71 : v 71 := u7x1 (d15682 v h) b72 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  exact u3x3 h.g23.c3244 (neg2 b120) (neg2 b71) b4

theorem d15685 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 105 ∨ ¬ v 41 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b19 : v 19 := u3x2 h.g26.c3494 (neg2 b159) (neg2 b73)
  have b43 : v 43 := u3x2 h.g22.c3132 (neg2 b105) (neg2 b85)
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d15686 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 265 ∨ v 161 ∨ v 107 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 41 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b161 : ¬ v 161 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : ¬ v 107 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b69 : ¬ v 69 := u11x0 (d15684 v h) (neg2 b163) (neg2 b122) b161 b107 b42 b18 b4 (neg2 b41) b118 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b159 : ¬ v 159 := u4x0 (d15685 v h) (neg2 b105) (neg2 b41) (neg2 b17)
  have b162 : v 162 := u5x4 h.g26.c3523 (neg2 b163) b159 b160 b161
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b72 : ¬ v 72 := u3x1 h.g26.c3517 (neg2 b162) b6
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  exact u3x3 h.g23.c3244 (neg2 b120) (neg2 b71) b4

theorem d15687 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 227 ∨ v 119 ∨ v 155 ∨ ¬ v 74 ∨ v 226 ∨ v 154 ∨ v 195 ∨ ¬ v 199 ∨ v 194 ∨ ¬ v 158 ∨ v 197 ∨ v 42 ∨ v 4 ∨ ¬ v 41 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inl z))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b196 : v 196 := u5x2 h.g29.c3755 (neg2 b199) b195 b197 b198
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b19 : v 19 := u3x2 h.g28.c3734 (neg2 b196) (neg2 b74)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b120 : ¬ v 120 := u3x0 h.g23.c3247 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d15688 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 265 ∨ v 27 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b265 : ¬ v 265 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b261 : ¬ v 261 := u10x0 (d15686 v h) b265 b161 b107 b42 b18 b4 (neg2 b41) b118 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u4x1 (d15659 v h) b18 (neg2 b158) b265
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b72 : ¬ v 72 := u17x0 (d15687 v h) b227 b119 b155 (neg2 b74) b226 b154 b195 (neg2 b199) b194 (neg2 b158) b197 b42 b4 (neg2 b41) b118 (neg2 b225)
  have b71 : v 71 := u7x1 (d15682 v h) b72 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b8 : v 8 := u5x0 (d12033 v h) (neg2 b69) b112 b110 (neg2 b71)
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b77 : v 77 := u7x4 (d15478 v h) (neg2 b41) b80 b78 (neg2 b8) (neg2 b3) (neg2 b17)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15689 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 105 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b195 : v 195 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b105 : v 105 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b19 : v 19 := u3x2 h.g28.c3726 (neg2 b195) (neg2 b73)
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b51 : v 51 := u3x2 h.g22.c3133 (neg2 b105) (neg2 b89)
  exact u4x4 h.g5.c450 (neg2 b17) (neg2 b19) (neg2 b49) (neg2 b51)

theorem d15690 (v : Nat → Prop) (h : Inputs v) : v 265 ∨ v 27 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b265 : ¬ v 265 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b261 : ¬ v 261 := u10x0 (d15686 v h) b265 b161 b107 b42 b18 b4 (neg2 b41) b118 (neg2 b225)
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b69 : ¬ v 69 := u13x0 (d15688 v h) b265 b27 b42 b18 b4 (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b118 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b72 : ¬ v 72 := u3x1 h.g29.c3749 (neg2 b198) b6
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b29 : v 29 := u19x0 (d15383 v h) b226 b74 b190 b18 b119 b227 b191 b155 b118 b156 b192 b120 b228 (neg2 b79) b27 (neg2 b3) b154 (neg2 b25)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u5x5 h.g11.c1177 b6 b10 (neg2 b70) (neg2 b71) b76

theorem d15691 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 69 ∨ ¬ v 158 ∨ v 27 ∨ v 18 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : v 71 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b8 : v 8 := u5x0 h.g11.c1222 (neg2 b69) b78 (neg2 b71) b80
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b77 : v 77 := u7x4 (d15478 v h) (neg2 b41) b80 b78 (neg2 b8) (neg2 b3) (neg2 b17)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b12 : v 12 := u5x2 h.g11.c1159 b6 (neg2 b69) (neg2 b71) b76
  have b30 : v 30 := u5x2 h.g15.c1728 b27 (neg2 b77) (neg2 b79) b76
  exact u4x4 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25) (neg2 b30)

theorem d15692 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 127 ∨ v 27 ∨ v 42 ∨ v 18 ∨ v 4 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b190 : ¬ v 190 := u3x0 h.g28.c3692 (neg2 b69) b4
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b191 : ¬ v 191 := u3x0 h.g28.c3701 (neg2 b74) b18
  have b71 : ¬ v 71 := u12x0 (d15691 v h) (neg2 b69) (neg2 b158) b27 b18 b4 (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) (neg2 b225)
  have b72 : v 72 := u7x0 (d15682 v h) b71 b70 b42 b18 (neg2 b41) (neg2 b17)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3716 (neg2 b72) b4
  have b229 : ¬ v 229 := u3x0 h.g31.c3948 (neg2 b72) b4
  have b124 : v 124 := u5x2 h.g24.c3291 (neg2 b127) b123 b125 b126
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b19 : v 19 := u3x2 h.g23.c3270 (neg2 b124) (neg2 b74)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b43 : ¬ v 43 := u4x3 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41)
  have b192 : ¬ v 192 := u3x0 h.g28.c3712 (neg2 b87) b42
  have b228 : ¬ v 228 := u3x0 h.g31.c3944 (neg2 b87) b42
  have b194 : ¬ v 194 := u5x0 h.g28.c3722 b190 b191 b192 b193
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g37.c4736 b6 (neg2 b127) b43 b194 b230

theorem d15693 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b42 : ¬ v 42 := u4x3 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b41)
  have b27 : ¬ v 27 := u7x0 (d15681 v h) (neg2 b26) (neg2 b41) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b125 : ¬ v 125 := u3x0 h.g24.c3279 (neg2 b79) b27
  have b265 : v 265 := u12x0 (d15690 v h) b27 b42 b18 b4 (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b118 (neg2 b225)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b261 : ¬ v 261 := u3x0 h.g45.c6432 (neg2 b127) b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u13x0 (d15692 v h) (neg2 b127) b27 b42 b18 b4 (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b123 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b191 : ¬ v 191 := u3x0 h.g28.c3700 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b126 : v 126 := u5x4 h.g24.c3291 (neg2 b127) b123 b124 b125
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b72 : ¬ v 72 := u3x1 h.g24.c3285 (neg2 b126) b6
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b192 : ¬ v 192 := u3x0 h.g28.c3708 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b29 : v 29 := u19x0 (d15383 v h) b226 b74 b190 b18 b119 b227 b191 b155 b118 b156 b192 b120 b228 (neg2 b79) b27 (neg2 b3) b154 (neg2 b25)
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u5x5 h.g11.c1177 b6 b10 (neg2 b70) (neg2 b71) b76

theorem d15695 (v : Nat → Prop) (h : Inputs v) : v 70 ∨ v 72 ∨ ¬ v 69 ∨ v 18 ∨ v 43 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : ¬ v 70 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b75 : ¬ v 75 := u5x3 h.g12.c1412 b18 b21 b70 b72
  have b241 : ¬ v 241 := u3x0 h.g32.c4024 (neg2 b74) b21
  have b205 : ¬ v 205 := u3x0 h.g29.c3792 (neg2 b74) b21
  have b169 : ¬ v 169 := u3x0 h.g26.c3560 (neg2 b74) b21
  have b133 : ¬ v 133 := u3x0 h.g24.c3328 (neg2 b74) b21
  have b134 : ¬ v 134 := u3x0 h.g24.c3335 (neg2 b71) b10
  have b170 : ¬ v 170 := u3x0 h.g26.c3567 (neg2 b71) b10
  have b242 : ¬ v 242 := u3x0 h.g32.c4031 (neg2 b71) b10
  have b206 : ¬ v 206 := u3x0 h.g29.c3799 (neg2 b71) b10
  have b76 : v 76 := u8x1 (d10763 v h) b75 b43 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  exact u10x10 (d12090 v h) (neg2 b76) b242 b170 b206 b134 b169 b205 b241 b133 b21

theorem d15696 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ v 18 ∨ ¬ v 27 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b70 : v 70 := u11x0 (d15695 v h) b72 (neg2 b69) b18 b43 b26 (neg2 b41) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b31 : ¬ v 31 := u4x3 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b77 : v 77 := u7x5 (d14934 v h) b78 b23 b47 (neg2 b41) b80 (neg2 b17)
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  exact u8x8 (d12305 v h) b72 b31 b18 b26 (neg2 b77) (neg2 b75) (neg2 b73) (neg2 b25)

theorem d15697 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 19 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b75 : v 75 := u5x3 h.g11.c1148 b6 (neg2 b69) (neg2 b70) (neg2 b72)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u12x12 (d11734 v h) (neg2 b69) b235 b197 b161 b125 b198 b126 b162 b160 b124 b196 b6

theorem d15699 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 71 ∨ v 70 ∨ ¬ v 72 ∨ ¬ v 69 ∨ v 18 ∨ v 43 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b12 : v 12 := u5x2 h.g10.c1130 b6 b73 b75 (neg2 b72)
  have b76 : v 76 := u8x1 (d10763 v h) b75 b43 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b21 : v 21 := u5x1 h.g12.c1410 b18 b70 b71 (neg2 b76)
  have b48 : v 48 := u5x4 h.g18.c2269 b43 b73 b46 b75
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  exact u5x5 h.g14.c1658 b26 b29 b70 (neg2 b79) b32

theorem d15700 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 124 ∨ v 196 ∨ v 160 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ ¬ v 69 ∨ v 19 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  exact u12x12 (d11734 v h) (neg2 b69) b235 b197 b161 b125 b198 b126 b162 b160 b124 b196 b6

theorem d15701 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 18 ∨ ¬ v 27 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b72 : v 72 := u12x0 (d15696 v h) (neg2 b69) b18 (neg2 b27) b26 (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b123 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b76 : v 76 := u8x1 (d10763 v h) b75 b43 (neg2 b41) b73 (neg2 b69) b6 (neg2 b3)
  have b71 : v 71 := u13x1 (d15699 v h) b75 b70 (neg2 b72) (neg2 b69) b18 b43 b26 (neg2 b41) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  exact u13x13 (d15347 v h) (neg2 b76) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159

theorem d15702 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 69 ∨ v 18 ∨ v 43 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 137 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : ¬ v 137 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u7x2 (d12372 v h) b72 b18 b26 b69 (neg2 b17) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b23 : v 23 := u5x3 h.g12.c1379 b18 b69 b22 b72
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x3 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41)
  have b76 : ¬ v 76 := u8x3 (d12046 v h) b22 b209 b245 b6 b12 (neg2 b71) b137
  have b10 : v 10 := u5x1 h.g11.c1180 b6 (neg2 b70) b14 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41) (neg2 b45)

theorem d15703 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 127 ∨ v 105 ∨ ¬ v 72 ∨ ¬ v 70 ∨ v 43 ∨ v 19 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b159 : v 159 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inl z))
  have b105 : ¬ v 105 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b85 : v 85 := u2x1 h.g26.c3491 (neg2 b159)
  have b73 : ¬ v 73 := u3x1 h.g26.c3494 (neg2 b159) b19
  have b195 : ¬ v 195 := u3x0 h.g28.c3729 (neg2 b85) b43
  have b231 : ¬ v 231 := u3x0 h.g31.c3961 (neg2 b85) b43
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b199 : ¬ v 199 := u7x5 (d11410 v h) b6 (neg2 b70) b198 b19 b195 b105
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  exact u5x5 h.g43.c5928 b23 b127 b47 b199 b235

theorem d15704 (v : Nat → Prop) (h : Inputs v) : v 105 ∨ ¬ v 72 ∨ ¬ v 70 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b105 : ¬ v 105 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b159 : ¬ v 159 := u10x0 (d15703 v h) b127 b105 (neg2 b72) (neg2 b70) b43 b19 (neg2 b41) (neg2 b3) (neg2 b225)
  have b163 : ¬ v 163 := u5x0 h.g26.c3523 b159 b160 b161 b162
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b195 : v 195 := u5x1 h.g29.c3755 (neg2 b199) b196 b197 b198
  have b89 : v 89 := u2x1 h.g28.c3723 (neg2 b195)
  have b73 : ¬ v 73 := u3x1 h.g28.c3726 (neg2 b195) b19
  have b49 : v 49 := u2x1 (d7930 v h) (neg2 b89)
  have b14 : v 14 := u5x3 h.g10.c1127 b6 b73 (neg2 b70) (neg2 b72)
  have b51 : ¬ v 51 := u4x3 h.g6.c562 (neg2 b25) (neg2 b27) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c314 (neg2 b3) (neg2 b14) (neg2 b49)
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b231 : ¬ v 231 := u3x0 h.g31.c3962 (neg2 b89) b51
  have b235 : v 235 := u5x4 h.g43.c5934 b23 b127 b47 b55
  exact u4x4 (d12728 v h) (neg2 b235) b231 b233 b234

theorem d15705 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 71 ∨ ¬ v 73 ∨ ¬ v 72 ∨ v 74 ∨ ¬ v 70 ∨ v 18 ∨ v 43 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b76 : v 76 := u5x4 h.g18.c2303 b43 b45 b74 b75
  have b48 : v 48 := u5x4 h.g18.c2305 b43 b45 b74 b75
  have b22 : v 22 := u5x2 h.g12.c1401 b18 (neg2 b73) b71 (neg2 b76)
  have b32 : ¬ v 32 := u4x1 h.g6.c539 (neg2 b25) (neg2 b41) (neg2 b48)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  exact u5x5 h.g14.c1676 b26 b29 b30 (neg2 b79) b32

theorem d15706 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 231 ∨ v 195 ∨ v 159 ∨ v 126 ∨ v 162 ∨ v 234 ∨ v 198 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 19 ∨ v 123 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inl z))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b126 : ¬ v 126 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b199 : ¬ v 199 := u5x0 h.g29.c3755 b195 b196 b197 b198
  have b163 : v 163 := u4x1 h.g36.c4609 b127 b199 b235
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  exact u5x5 h.g26.c3523 (neg2 b163) b159 b160 b161 b162

theorem d15707 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b18 : ¬ v 18 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u8x0 (d15693 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b69 : ¬ v 69 := u11x0 (d15701 v h) b18 (neg2 b27) b26 (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b123 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b72 : v 72 := u11x0 (d15702 v h) b69 b18 b43 b26 (neg2 b41) (neg2 b3) (neg2 b79) (neg2 b25) b137 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b105 : v 105 := u9x0 (d15704 v h) (neg2 b72) (neg2 b70) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b159 : ¬ v 159 := u4x0 (d15685 v h) (neg2 b105) (neg2 b41) (neg2 b17)
  have b195 : ¬ v 195 := u3x0 (d15689 v h) (neg2 b105) (neg2 b17)
  have b231 : ¬ v 231 := u3x0 h.g31.c3958 (neg2 b73) b19
  have b75 : ¬ v 75 := u13x0 (d15706 v h) b231 b195 b159 b126 b162 b234 b198 b160 b196 b124 b19 b123
  have b10 : v 10 := u5x1 h.g11.c1175 b6 (neg2 b70) b75 (neg2 b72)
  have b71 : v 71 := u14x1 (d15705 v h) b75 (neg2 b73) (neg2 b72) b74 (neg2 b70) b18 b43 b26 (neg2 b41) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b45 : ¬ v 45 := u4x3 h.g3.c284 (neg2 b3) (neg2 b10) (neg2 b41)
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b76 : v 76 := u5x4 h.g18.c2303 b43 b45 b74 b75
  exact u13x13 (d15347 v h) (neg2 b76) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159

theorem d15708 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u9x0 (d15707 v h) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u8x0 (d15693 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b137 : ¬ v 137 := u2x0 h.g24.c3350 b81
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b101 : ¬ v 101 := u2x1 (d12733 v h) (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b47 : ¬ v 47 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41)
  have b77 : v 77 := u7x5 (d14934 v h) b78 b23 b47 (neg2 b41) b80 (neg2 b17)
  have b30 : v 30 := u5x2 h.g14.c1647 b26 (neg2 b77) (neg2 b79) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b209 : ¬ v 209 := u3x0 h.g29.c3816 (neg2 b69) b12
  have b245 : ¬ v 245 := u3x0 h.g32.c4048 (neg2 b69) b12
  have b85 : ¬ v 85 := u5x1 h.g17.c2213 b42 b46 b71 b72
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b139 : ¬ v 139 := u3x0 h.g24.c3371 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u10x10 (d11808 v h) b22 b139 b211 b247 (neg2 b75) b6 b209 b245 b12 b137

theorem d15709 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b159 : ¬ v 159 := u3x0 h.g26.c3493 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u9x0 (d15707 v h) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u8x0 (d15693 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b70 : ¬ v 70 := u11x0 (d15708 v h) b72 (neg2 b69) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u5x1 h.g14.c1629 b26 b70 (neg2 b79) b72
  have b29 : v 29 := u5x1 h.g14.c1656 b26 b70 (neg2 b79) b72
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b85 : ¬ v 85 := u3x1 h.g22.c3099 (neg2 b101) b42
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b41)
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b71 : v 71 := u5x3 h.g17.c2222 b42 b45 b70 b72
  have b47 : v 47 := u5x3 h.g17.c2228 b42 b45 b70 b72
  have b87 : ¬ v 87 := u5x3 h.g17.c2225 b42 b45 b70 b72
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b160 : ¬ v 160 := u4x0 (d15683 v h) (neg2 b106) (neg2 b41) (neg2 b17)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b14 : ¬ v 14 := u4x1 h.g3.c286 (neg2 b3) (neg2 b41) (neg2 b47)
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b20 : v 20 := u5x0 h.g13.c1451 b77 (neg2 b74) b23 b80
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b12 : v 12 := u5x2 h.g11.c1189 b6 b10 b14 b76
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  have b236 : ¬ v 236 := u4x1 (d10932 v h) (neg2 b69) (neg2 b20) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b30 : ¬ v 30 := u4x3 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b25)
  have b46 : ¬ v 46 := u4x3 h.g3.c285 (neg2 b3) (neg2 b12) (neg2 b41)
  have b202 : ¬ v 202 := u3x0 h.g29.c3776 (neg2 b79) b28
  have b238 : ¬ v 238 := u3x0 h.g32.c4008 (neg2 b79) b28
  have b78 : v 78 := u5x2 h.g11.c1195 b8 b77 (neg2 b71) b80
  have b200 : ¬ v 200 := u3x0 h.g29.c3758 (neg2 b69) b8
  have b239 : ¬ v 239 := u3x0 h.g32.c4018 (neg2 b88) b44
  have b203 : ¬ v 203 := u3x0 h.g29.c3786 (neg2 b88) b44
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b201 : ¬ v 201 := u3x0 h.g29.c3768 (neg2 b78) b28
  have b237 : ¬ v 237 := u3x0 h.g31.c4000 (neg2 b78) b28
  have b204 : ¬ v 204 := u5x0 h.g29.c3788 b200 b201 b202 b203
  have b240 : ¬ v 240 := u5x0 h.g32.c4020 b236 b237 b238 b239
  exact u5x5 h.g42.c5684 b30 b132 b46 b204 b240

theorem d15710 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u9x0 (d15707 v h) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b43 : ¬ v 43 := u4x3 h.g6.c534 (neg2 b25) (neg2 b27) (neg2 b41)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b26 : ¬ v 26 := u8x0 (d15693 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b154 : ¬ v 154 := u3x0 h.g25.c3460 (neg2 b69) b4
  have b72 : v 72 := u10x0 (d15709 v h) (neg2 b69) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b70 : ¬ v 70 := u5x0 (d15697 v h) (neg2 b72) (neg2 b69) b19 b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b107 : ¬ v 107 := u2x0 (d12733 v h) (neg2 b101)
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b106 : v 106 := u3x0 (d7935 v h) b107 b105
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b155 : ¬ v 155 := u2x0 h.g25.c3466 b86
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b119 : v 119 := u5x2 h.g23.c3258 (neg2 b122) b118 b120 b121
  have b78 : ¬ v 78 := u3x1 h.g23.c3238 (neg2 b119) b26
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  have b20 : v 20 := u9x1 (d15467 v h) b80 b78 (neg2 b74) (neg2 b69) b8 b77 (neg2 b3) (neg2 b17)
  exact u8x8 (d15469 v h) (neg2 b41) (neg2 b20) b80 b78 b8 b77 (neg2 b3) (neg2 b17)

theorem d15711 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 69 ∨ v 42 ∨ ¬ v 27 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b71 : v 71 := u8x4 (d15173 v h) b72 (neg2 b79) b26 (neg2 b17) b69 (neg2 b41) (neg2 b25)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b12 : ¬ v 12 := u4x1 h.g2.c229 (neg2 b3) (neg2 b25) (neg2 b30)
  have b22 : ¬ v 22 := u4x1 h.g4.c369 (neg2 b17) (neg2 b25) (neg2 b30)
  have b46 : ¬ v 46 := u4x3 h.g6.c537 (neg2 b25) (neg2 b30) (neg2 b41)
  have b5 : v 5 := u2x1 (d7934 v h) (neg2 b105)
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b176 : ¬ v 176 := u4x0 (d11657 v h) b22 b12 b6
  have b87 : ¬ v 87 := u5x3 h.g17.c2189 b42 b69 b46 b72
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b209 : ¬ v 209 := u3x0 h.g29.c3817 (neg2 b73) b22
  have b245 : ¬ v 245 := u3x0 h.g32.c4049 (neg2 b73) b22
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b211 : ¬ v 211 := u3x0 h.g30.c3836 (neg2 b88) b46
  have b247 : ¬ v 247 := u3x0 h.g32.c4068 (neg2 b88) b46
  exact u8x8 (d11143 v h) (neg2 b71) b140 b245 b209 b211 b247 b176 b12

theorem d15712 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b26 : ¬ v 26 := u8x0 (d15693 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : v 18 := u9x0 (d15707 v h) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b4 : ¬ v 4 := u4x1 h.g2.c197 (neg2 b3) (neg2 b17) (neg2 b18)
  have b42 : ¬ v 42 := u4x3 h.g5.c421 (neg2 b17) (neg2 b18) (neg2 b41)
  have b69 : ¬ v 69 := u9x0 (d15710 v h) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b72 : v 72 := u10x0 (d15711 v h) b69 b42 (neg2 b27) b26 (neg2 b41) (neg2 b3) (neg2 b79) (neg2 b25) (neg2 b225)
  have b105 : v 105 := u9x0 (d15704 v h) (neg2 b72) (neg2 b70) (neg2 b27) (neg2 b41) (neg2 b3) (neg2 b25) b123 (neg2 b225)
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b85 : ¬ v 85 := u4x0 (d12367 v h) (neg2 b27) (neg2 b105) (neg2 b25)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : ¬ v 158 := u5x0 h.g26.c3490 b154 b155 b156 b157
  exact u2x2 (d12718 v h) b261 b158

theorem d15713 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 27 ∨ v 26 ∨ ¬ v 41 ∨ ¬ v 3 ∨ v 80 ∨ ¬ v 25 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b106 : v 106 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b70 : ¬ v 70 := u3x1 h.g22.c3137 (neg2 b106) b6
  have b78 : ¬ v 78 := u3x1 h.g22.c3138 (neg2 b106) b27
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b77 : ¬ v 77 := u3x1 h.g22.c3097 (neg2 b101) b26
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  have b20 : v 20 := u9x1 (d15072 v h) (neg2 b74) b80 b77 b8 b27 (neg2 b3) (neg2 b25) (neg2 b17)
  exact u8x8 (d15469 v h) (neg2 b41) (neg2 b20) b80 b78 b8 b77 (neg2 b3) (neg2 b17)

theorem d15714 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 80 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b26 : ¬ v 26 := u8x0 (d15693 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b27 : ¬ v 27 := u8x0 (d15712 v h) (neg2 b41) (neg2 b3) (neg2 b79) b80 (neg2 b25) b81 (neg2 b225)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b106 : ¬ v 106 := u8x0 (d15713 v h) b27 b26 (neg2 b41) (neg2 b3) b80 (neg2 b25) (neg2 b225)
  have b105 : v 105 := u3x2 (d7935 v h) b106 b107
  have b69 : ¬ v 69 := u3x1 h.g22.c3129 (neg2 b105) b6
  have b77 : ¬ v 77 := u3x1 h.g22.c3130 (neg2 b105) b27
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b20 : ¬ v 20 := u8x2 (d12602 v h) (neg2 b17) (neg2 b41) b80 (neg2 b3) (neg2 b70) b78 b77
  have b8 : ¬ v 8 := u7x3 (d15478 v h) (neg2 b41) b80 b78 b77 (neg2 b3) (neg2 b17)
  exact u8x8 (d15375 v h) (neg2 b105) b8 b20 b80 b78 b27 (neg2 b3) (neg2 b17)

theorem d15715 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 23 ∨ ¬ v 88 ∨ v 76 ∨ v 233 ∨ v 125 ∨ v 74 ∨ v 124 ∨ v 231 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b47 : v 47 := u5x2 h.g43.c5928 b23 b127 b199 b235
  have b163 : v 163 := u5x2 h.g35.c4447 b18 b127 b199 b235
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b2 : v 2 := u2x1 (d8047 v h) (neg2 b122)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b13 : ¬ v 13 := u4x1 h.g1.c124 (neg2 b2) (neg2 b42) (neg2 b47)
  exact u4x4 (d7877 v h) b76 b74 b13 b5

theorem d15716 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 230 ∨ v 122 ∨ v 194 ∨ ¬ v 43 ∨ ¬ v 220 ∨ v 71 ∨ v 72 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  exact u5x5 h.g44.c6172 b16 b122 b48 b194 b230

theorem d15717 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b105 : ¬ v 105 := u3x0 h.g22.c3129 (neg2 b69) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b72 : ¬ v 72 := u5x1 (d15697 v h) (neg2 b70) (neg2 b69) b19 b6
  have b71 : ¬ v 71 := u4x1 (d11618 v h) b6 (neg2 b70) b105
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b14 : v 14 := u5x3 h.g11.c1153 b6 (neg2 b69) (neg2 b70) b76
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b23 : ¬ v 23 := u4x3 h.g2.c202 (neg2 b3) (neg2 b14) (neg2 b17)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b43 : v 43 := u15x0 (d15715 v h) b23 (neg2 b88) b76 b233 b125 b74 b124 b231 b18 (neg2 b26) (neg2 b27) b41 b123 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b5 : ¬ v 5 := u11x0 (d15716 v h) b230 b122 b194 (neg2 b43) (neg2 b220) b71 b72 (neg2 b26) (neg2 b27) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b32 : ¬ v 32 := u4x3 h.g4.c371 (neg2 b17) (neg2 b24) (neg2 b25)
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b217 : ¬ v 217 := u3x0 h.g30.c3866 (neg2 b69) b16
  have b219 : ¬ v 219 := u3x0 h.g30.c3884 (neg2 b79) b32
  exact u4x4 h.g30.c3888 (neg2 b220) b217 b218 b219

theorem d15718 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 15 ∨ ¬ v 220 ∨ v 76 ∨ v 10 ∨ v 277 ∨ v 199 ∨ v 43 ∨ v 5 ∨ v 73 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 18 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b220 : v 220 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b277 : ¬ v 277 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b12 : v 12 := u5x2 h.g11.c1183 b6 b10 b75 b76
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b16 : ¬ v 16 := u4x3 h.g0.c27 (neg2 b11) (neg2 b15) (neg2 b12)
  have b42 : ¬ v 42 := u4x2 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b46)
  have b279 : ¬ v 279 := u3x0 h.g46.c6585 (neg2 b220) b16
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  exact u3x3 h.g46.c6589 (neg2 b280) (neg2 b235) b6

theorem d15719 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 21 ∨ v 182 ∨ v 199 ∨ v 43 ∨ v 119 ∨ v 5 ∨ v 73 ∨ ¬ v 2 ∨ ¬ v 69 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ v 19 ∨ v 181 ∨ v 378 ∨ v 376 ∨ ¬ v 3 ∨ ¬ v 79 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b162 : v 162 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b182 : ¬ v 182 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b181 : ¬ v 181 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b277 : ¬ v 277 := u3x0 h.g46.c6564 (neg2 b122) b4
  have b278 : ¬ v 278 := u3x0 h.g46.c6573 (neg2 b163) b6
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b375 : ¬ v 375 := u3x0 h.g55.c7374 (neg2 b225) b33
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b76 : ¬ v 76 := u3x1 h.g26.c3518 (neg2 b162) b19
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b32 : ¬ v 32 := u4x3 h.g0.c69 (neg2 b2) (neg2 b15) (neg2 b26)
  have b183 : ¬ v 183 := u3x0 h.g27.c3652 (neg2 b79) b32
  have b184 : ¬ v 184 := u4x0 h.g28.c3656 b181 b182 b183
  have b373 : ¬ v 373 := u2x0 h.g55.c7357 b184
  have b75 : v 75 := u14x0 (d15718 v h) (neg2 b15) (neg2 b220) b76 b10 b277 b199 b43 b5 b73 (neg2 b2) (neg2 b69) b18 b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b42 : v 42 := u5x2 h.g35.c4465 b18 b127 b199 b235
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b374 : v 374 := u4x2 h.g55.c7381 (neg2 b84) b373 b375
  have b24 : v 24 := u5x0 h.g44.c6256 b127 b48 (neg2 b220) b235
  have b37 : v 37 := u3x2 h.g55.c7370 (neg2 b374) (neg2 b208)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g5.c417 (neg2 b21) (neg2 b24) (neg2 b37)
  have b279 : ¬ v 279 := u3x0 h.g46.c6585 (neg2 b220) b16
  have b230 : v 230 := u5x4 h.g44.c6211 b16 b40 b158 (neg2 b220)
  have b280 : v 280 := u5x4 h.g46.c6594 (neg2 b69) b277 b278 b279
  exact u3x3 h.g46.c6588 (neg2 b280) (neg2 b230) b4

theorem d15720 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 13 ∨ ¬ v 216 ∨ v 233 ∨ v 199 ∨ ¬ v 2 ∨ v 231 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b216 : v 216 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b231 : ¬ v 231 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b58 : v 58 := u5x4 h.g35.c4467 b18 b127 b42 b199
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  have b57 : ¬ v 57 := u4x2 h.g7.c589 (neg2 b25) (neg2 b26) (neg2 b58)
  have b59 : ¬ v 59 := u4x3 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g2.c180 (neg2 b2) (neg2 b13) (neg2 b58)
  have b96 : v 96 := u2x1 h.g31.c3979 (neg2 b234)
  have b382 : ¬ v 382 := u2x0 (d8087 v h) b57
  have b383 : ¬ v 383 := u3x0 h.g56.c7443 (neg2 b163) b59
  have b384 : ¬ v 384 := u3x0 h.g56.c7455 (neg2 b216) b63
  exact u4x4 h.g56.c7456 (neg2 b96) b382 b383 b384

theorem d15721 (v : Nat → Prop) (h : Inputs v) : v 76 ∨ ¬ v 42 ∨ v 75 ∨ ¬ v 87 ∨ v 43 ∨ v 5 ∨ v 73 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b76 : ¬ v 76 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b87 : v 87 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b46 : v 46 := u5x2 h.g18.c2270 b43 b73 (neg2 b87) b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  exact u4x4 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42) (neg2 b46)

theorem d15722 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 43 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b70 : ¬ v 70 := u10x0 (d15717 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b86 : ¬ v 86 := u3x1 h.g22.c3140 (neg2 b106) b43
  have b182 : ¬ v 182 := u2x0 h.g27.c3640 b86
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b66 : ¬ v 66 := u3x1 h.g22.c3136 (neg2 b106) b5
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b181 : ¬ v 181 := u2x0 h.g27.c3632 b85
  have b177 : ¬ v 177 := u2x0 h.g27.c3607 b85
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b322 : ¬ v 322 := u3x0 h.g50.c6935 (neg2 b225) b41
  have b350 : ¬ v 350 := u3x0 h.g52.c7167 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b347 : ¬ v 347 := u3x0 h.g52.c7142 (neg2 b225) b33
  have b162 : ¬ v 162 := u21x0 (d15719 v h) (neg2 b21) b182 b199 b43 b119 b5 b73 (neg2 b2) (neg2 b69) b18 b4 (neg2 b26) b19 b181 b378 b376 (neg2 b3) (neg2 b79) b33 (neg2 b225)
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b75 : ¬ v 75 := u3x1 h.g26.c3510 (neg2 b161) b19
  have b67 : ¬ v 67 := u3x1 h.g26.c3508 (neg2 b161) b5
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b223 : ¬ v 223 := u3x0 h.g30.c3911 (neg2 b87) b41
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b349 : v 349 := u4x2 h.g53.c7174 (neg2 b87) b348 b350
  have b45 : v 45 := u7x0 (d8341 v h) b322 b350 b41 b66 (neg2 b208) b67
  have b37 : v 37 := u6x4 (d14620 v h) b67 b115 (neg2 b225) b33 b223
  have b88 : ¬ v 88 := u6x0 (d15332 v h) b33 b115 b223 b41 (neg2 b225)
  have b216 : v 216 := u2x1 h.g52.c7158 (neg2 b349)
  have b179 : ¬ v 179 := u2x0 h.g27.c3623 b88
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  have b180 : ¬ v 180 := u4x0 h.g27.c3631 b177 b178 b179
  have b345 : ¬ v 345 := u2x0 h.g52.c7125 b180
  have b42 : v 42 := u11x0 (d15720 v h) (neg2 b13) (neg2 b216) b233 b199 (neg2 b2) b231 b18 (neg2 b26) (neg2 b27) (neg2 b25)
  have b34 : ¬ v 34 := u4x0 h.g7.c626 (neg2 b37) (neg2 b42) (neg2 b45)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b76 : v 76 := u8x0 (d15721 v h) (neg2 b42) b75 (neg2 b87) b43 b5 b73 (neg2 b2)
  have b121 : ¬ v 121 := u3x0 h.g23.c3253 (neg2 b76) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3949 (neg2 b76) b18
  have b234 : ¬ v 234 := u3x0 h.g31.c3982 (neg2 b76) b19
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b83 : v 83 := u2x1 h.g23.c3242 (neg2 b120)
  have b23 : v 23 := u5x0 h.g43.c5931 b127 b47 (neg2 b216) b235
  have b346 : v 346 := u4x2 h.g52.c7149 (neg2 b83) b345 b347
  have b228 : ¬ v 228 := u3x0 h.g31.c3943 (neg2 b83) b34
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g5.c416 (neg2 b21) (neg2 b23) (neg2 b37)
  have b194 : ¬ v 194 := u3x1 h.g52.c7135 (neg2 b346) b34
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  exact u5x5 h.g43.c5883 b14 b39 b158 b194 b230

theorem d15723 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 72 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b70 : ¬ v 70 := u10x0 (d15717 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b231 : ¬ v 231 := u3x0 h.g31.c3957 (neg2 b69) b6
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b21 : ¬ v 21 := u11x0 (d15722 v h) b43 (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b71 : v 71 := u5x3 h.g12.c1409 b18 b21 b70 b72
  have b75 : ¬ v 75 := u5x3 h.g12.c1412 b18 b21 b70 b72
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b197 : ¬ v 197 := u3x0 h.g28.c3741 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b233 : ¬ v 233 := u3x0 h.g31.c3973 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b121 : v 121 := u5x4 h.g23.c3258 (neg2 b122) b118 b119 b120
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b46 : v 46 := u5x2 h.g18.c2267 b43 b73 b75 b76
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b42 : v 42 := u3x2 h.g23.c3255 (neg2 b121) (neg2 b88)
  exact u4x4 h.g1.c123 (neg2 b2) (neg2 b11) (neg2 b42) (neg2 b46)

theorem d15724 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 42 ∨ ¬ v 43 ∨ v 72 ∨ v 5 ∨ v 70 ∨ v 18 ∨ v 189 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b21 : v 21 := u5x1 h.g12.c1409 b18 b70 b71 b72
  have b45 : v 45 := u5x1 h.g17.c2222 b42 b70 b71 b72
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b267 : ¬ v 267 := u4x0 (d15559 v h) b10 b5 (neg2 b225)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b199 : ¬ v 199 := u3x1 h.g46.c6548 (neg2 b275) b5
  have b230 : ¬ v 230 := u5x4 h.g35.c4493 b18 (neg2 b122) b42 b199
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b37 : v 37 := u5x1 h.g40.c5236 b10 b158 (neg2 b208) b230
  have b35 : v 35 := u5x1 h.g36.c4674 b5 (neg2 b163) b189 (neg2 b235)
  exact u4x4 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43) (neg2 b45)

theorem d15725 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b70 : ¬ v 70 := u10x0 (d15717 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b227 : ¬ v 227 := u3x0 h.g31.c3933 (neg2 b74) b18
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b226 : ¬ v 226 := u3x0 h.g31.c3924 (neg2 b69) b4
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b189 : ¬ v 189 := u3x0 (d10349 v h) (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b43 : v 43 := u11x0 (d15723 v h) b72 (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b71 : v 71 := u10x0 (d15724 v h) b42 (neg2 b43) b72 b5 b70 b18 b189 (neg2 b3) (neg2 b225)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b120 : ¬ v 120 := u3x0 h.g23.c3244 (neg2 b71) b4
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b194 : ¬ v 194 := u3x1 h.g55.c7392 (neg2 b377) b42
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b158 : v 158 := u4x1 h.g34.c4365 b122 b194 b230
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b23 : v 23 := u5x3 h.g12.c1415 b18 b21 b70 b72
  have b48 : v 48 := u5x2 h.g44.c6172 b16 b122 b194 b230
  have b14 : ¬ v 14 := u4x1 h.g2.c202 (neg2 b3) (neg2 b17) (neg2 b23)
  have b47 : ¬ v 47 := u4x2 h.g5.c448 (neg2 b23) (neg2 b24) (neg2 b48)
  exact u5x5 h.g43.c5847 b14 b122 b47 b194 b230

theorem d15726 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b72 : v 72 := u10x0 (d15725 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b70 : ¬ v 70 := u10x0 (d15717 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b21 : ¬ v 21 := u11x0 (d15722 v h) b43 (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b267 : ¬ v 267 := u8x0 (d15523 v h) b157 b154 b155 b196 b43 b198 b195
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b71 : ¬ v 71 := u3x1 h.g26.c3509 (neg2 b161) b6
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  have b76 : ¬ v 76 := u5x4 h.g12.c1419 b18 b21 (neg2 b74) b71
  have b42 : v 42 := u3x2 h.g23.c3247 (neg2 b120) (neg2 b87)
  exact u8x8 (d15721 v h) b76 (neg2 b42) b75 (neg2 b87) b43 b5 b73 (neg2 b2)

theorem d15727 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 71 ∨ v 75 ∨ v 157 ∨ v 198 ∨ v 196 ∨ ¬ v 74 ∨ v 73 ∨ ¬ v 2 ∨ v 195 ∨ v 18 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 154 ∨ ¬ v 3 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : ¬ v 75 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b198 : ¬ v 198 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : ¬ v 73 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b195 : ¬ v 195 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b155 : ¬ v 155 := u3x0 h.g25.c3469 (neg2 b74) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b261 : ¬ v 261 := u2x1 (d12724 v h) (neg2 b267)
  have b10 : v 10 := u4x1 (d15559 v h) (neg2 b267) b5 (neg2 b225)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b91 : v 91 := u2x1 h.g28.c3739 (neg2 b197)
  have b156 : v 156 := u5x3 h.g26.c3490 (neg2 b158) b154 b155 b157
  have b76 : ¬ v 76 := u5x4 h.g12.c1419 b18 b21 (neg2 b74) b71
  have b50 : v 50 := u3x2 h.g25.c3480 (neg2 b156) (neg2 b91)
  have b11 : v 11 := u4x2 (d7889 v h) b75 b76 b5
  have b51 : ¬ v 51 := u4x3 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g1.c151 (neg2 b2) (neg2 b11) (neg2 b50)
  exact u5x5 h.g19.c2595 b51 b73 b54 (neg2 b91) b76

theorem d15728 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 42 ∨ v 121 ∨ v 162 ∨ v 119 ∨ v 160 ∨ v 159 ∨ v 118 ∨ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b161 : v 161 := u5x3 h.g26.c3523 (neg2 b163) b159 b160 b162
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b120 : v 120 := u5x3 h.g23.c3258 (neg2 b122) b118 b119 b121
  exact u3x3 h.g23.c3247 (neg2 b120) (neg2 b87) b42

theorem d15729 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 79 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b195 : ¬ v 195 := u3x0 h.g28.c3725 (neg2 b69) b6
  have b70 : ¬ v 70 := u10x0 (d15717 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b81 (neg2 b225)
  have b101 : v 101 := u2x0 (d12720 v h) b70
  have b2 : v 2 := u2x1 (d7932 v h) (neg2 b101)
  have b106 : v 106 := u3x1 (d15309 v h) (neg2 b101) b18
  have b73 : ¬ v 73 := u3x1 h.g22.c3096 (neg2 b101) b18
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b74 : v 74 := u2x1 h.g22.c3135 (neg2 b106)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b160 : ¬ v 160 := u3x0 h.g26.c3502 (neg2 b74) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3734 (neg2 b74) b19
  have b124 : ¬ v 124 := u3x0 h.g23.c3270 (neg2 b74) b19
  have b119 : ¬ v 119 := u3x0 h.g23.c3237 (neg2 b74) b18
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b72 : v 72 := u10x0 (d15725 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b198 : ¬ v 198 := u3x0 h.g29.c3749 (neg2 b72) b6
  have b234 : ¬ v 234 := u3x0 h.g31.c3981 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b157 : ¬ v 157 := u3x0 h.g26.c3484 (neg2 b72) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b75 : ¬ v 75 := u11x0 (d15700 v h) b124 b196 b160 b126 b162 b234 b198 (neg2 b69) b19 b6
  have b43 : v 43 := u10x0 (d15726 v h) (neg2 b69) (neg2 b26) (neg2 b27) b41 (neg2 b3) (neg2 b79) (neg2 b25) b33 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b71 : v 71 := u16x1 (d15727 v h) (neg2 b267) b75 b157 b198 b196 (neg2 b74) b73 (neg2 b2) b195 b18 (neg2 b26) (neg2 b27) b154 (neg2 b3) (neg2 b225)
  have b197 : v 197 := u5x3 h.g29.c3755 (neg2 b199) b195 b196 b198
  exact u3x3 h.g28.c3741 (neg2 b197) (neg2 b71) b6

theorem d15730 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 71 ∨ v 43 ∨ v 72 ∨ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b11 : v 11 := u5x2 h.g9.c804 b2 b69 b71 b72
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b58 : ¬ v 58 := u4x2 h.g7.c596 (neg2 b26) (neg2 b27) (neg2 b59)
  have b62 : ¬ v 62 := u4x3 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59)
  exact u5x5 h.g20.c2836 b58 b69 b62 b71 b72

theorem d15731 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 86 ∨ v 42 ∨ v 199 ∨ v 43 ∨ v 106 ∨ v 18 ∨ v 19 ∨ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b235 : v 235 := u5x4 h.g35.c4465 b18 b127 b42 b199
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b234 : v 234 := u4x3 (d12728 v h) (neg2 b235) b231 b233
  exact u3x3 h.g31.c3985 (neg2 b234) (neg2 b88) b43

theorem d15732 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 199 ∨ v 43 ∨ v 72 ∨ v 69 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 27 ∨ v 85 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b5 : v 5 := u9x0 (d15731 v h) b86 b42 b199 b43 b106 b18 b19 b85
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b71 : v 71 := u8x1 (d15730 v h) (neg2 b5) b43 b72 b69 (neg2 b26) (neg2 b27) (neg2 b225)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : v 230 := u5x4 h.g36.c4709 b6 b122 b43 b194
  exact u5x5 h.g31.c3954 (neg2 b230) b226 b227 b228 b229

theorem d15733 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 42 ∨ v 43 ∨ v 155 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 106 ∨ v 74 ∨ v 18 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 27 ∨ v 41 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b276 : ¬ v 276 := u3x0 h.g46.c6554 (neg2 b225) b1
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b231 : ¬ v 231 := u2x0 (d7961 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b2 : v 2 := u4x0 (d15569 v h) b18 b5 (neg2 b225)
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b266 : v 266 := u3x0 (d8057 v h) b267 b265
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b76 : ¬ v 76 := u13x0 (d15347 v h) b195 b231 b160 b124 b196 b123 b233 b125 b197 b161 b19 b159
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b261 : v 261 := u3x1 (d12717 v h) (neg2 b163) b6
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b23 : v 23 := u15x1 (d15715 v h) b43 (neg2 b88) b76 b233 b125 b74 b124 b231 b18 (neg2 b26) (neg2 b27) b41 b123 (neg2 b225)
  have b275 : v 275 := u4x1 (d12763 v h) b276 b5 (neg2 b261)
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b235 : ¬ v 235 := u4x0 (d12728 v h) b231 b233 b234
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b48 : ¬ v 48 := u4x3 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b42)
  have b24 : ¬ v 24 := u4x3 h.g0.c56 (neg2 b13) (neg2 b15) (neg2 b23)
  exact u5x5 h.g44.c6256 b24 b127 b48 (neg2 b220) b235

theorem d15734 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 72 ∨ v 69 ∨ v 18 ∨ v 4 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 27 ∨ v 41 ∨ v 123 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b74 : ¬ v 74 := u3x2 (d12722 v h) b18 b101
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b42 : v 42 := u12x0 (d15732 v h) b199 b43 b72 b69 b18 b4 (neg2 b26) b19 (neg2 b27) b85 (neg2 b225)
  have b5 : v 5 := u16x0 (d15733 v h) (neg2 b42) b43 b155 b160 b196 b124 b106 b74 b18 (neg2 b26) b19 (neg2 b27) b41 b123 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b71 : v 71 := u8x1 (d15730 v h) (neg2 b5) b43 b72 b69 (neg2 b26) (neg2 b27) (neg2 b225)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b125 : ¬ v 125 := u3x0 h.g23.c3277 (neg2 b71) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g35.c4447 b18 b127 b163 b199 b235

theorem d15735 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 42 ∨ v 155 ∨ v 119 ∨ v 160 ∨ v 196 ∨ v 106 ∨ ¬ v 26 ∨ v 19 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b105 : ¬ v 105 := u2x0 (d7934 v h) b5
  have b195 : ¬ v 195 := u2x0 (d7954 v h) b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x1 (d7935 v h) b106 b105
  have b265 : ¬ v 265 := u2x0 h.g45.c6463 b127
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b122 : ¬ v 122 := u5x0 h.g23.c3258 b118 b119 b120 b121
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b267 : v 267 := u3x1 (d8057 v h) b266 b265
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b24 : v 24 := u3x2 h.g45.c6486 (neg2 b267) (neg2 b220)
  have b198 : v 198 := u5x4 h.g29.c3755 (neg2 b199) b195 b196 b197
  have b16 : ¬ v 16 := u4x1 h.g2.c203 (neg2 b3) (neg2 b17) (neg2 b24)
  have b92 : v 92 := u2x1 h.g29.c3747 (neg2 b198)
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b50 : v 50 := u3x2 h.g26.c3488 (neg2 b157) (neg2 b92)
  have b380 : ¬ v 380 := u2x0 h.g55.c7415 b184
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  exact u4x4 (d8179 v h) b49 (neg2 b92) b380 (neg2 b225)

theorem d15736 (v : Nat → Prop) (h : Inputs v) : v 71 ∨ v 2 ∨ ¬ v 5 ∨ v 42 ∨ ¬ v 43 ∨ v 72 ∨ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b71 : ¬ v 71 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b46 : v 46 := u5x2 h.g17.c2186 b42 b69 b71 b72
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  exact u5x5 h.g9.c804 b2 b69 b11 b71 b72

theorem d15737 (v : Nat → Prop) (h : Inputs v) : v 72 ∨ v 69 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 33 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b72 : ¬ v 72 := fun z => rejected (Or.inl z)
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b329 : ¬ v 329 := u1x0 (d14337 v h) 
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b101 : ¬ v 101 := u2x0 h.g22.c3094 b69
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b155 : ¬ v 155 := u3x0 h.g25.c3468 (neg2 b70) b4
  have b227 : ¬ v 227 := u3x0 h.g31.c3932 (neg2 b70) b4
  have b119 : ¬ v 119 := u3x0 h.g23.c3236 (neg2 b70) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b106 : ¬ v 106 := u3x0 h.g22.c3137 (neg2 b70) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b332 : ¬ v 332 := u3x0 h.g51.c7018 (neg2 b225) b1
  have b43 : v 43 := u11x0 (d15734 v h) b72 b69 b18 b4 (neg2 b26) b19 (neg2 b27) b41 b123 (neg2 b225)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b5 : v 5 := u16x0 (d15735 v h) b42 b155 b119 b160 b196 b106 (neg2 b26) b19 b378 b376 b85 (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b71 : v 71 := u7x0 (d15736 v h) b2 (neg2 b5) b42 (neg2 b43) b72 b69
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b105 : v 105 := u4x3 (d11618 v h) b6 (neg2 b71) (neg2 b70)
  have b161 : ¬ v 161 := u3x0 h.g26.c3509 (neg2 b71) b6
  have b156 : ¬ v 156 := u3x0 h.g25.c3476 (neg2 b71) b4
  have b228 : ¬ v 228 := u3x0 h.g31.c3940 (neg2 b71) b4
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b73 : v 73 := u2x1 h.g22.c3127 (neg2 b105)
  have b88 : v 88 := u7x0 (d15213 v h) b156 b155 b160 b161 b18 b85
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b157 : v 157 := u5x4 h.g26.c3490 (neg2 b158) b154 b155 b156
  have b68 : ¬ v 68 := u5x2 (d12488 v h) b2 b156 (neg2 b158) b155
  have b377 : v 377 := u4x2 h.g55.c7406 (neg2 b88) b376 b378
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b76 : ¬ v 76 := u3x1 h.g26.c3485 (neg2 b157) b18
  have b220 : v 220 := u2x1 h.g55.c7390 (neg2 b377)
  have b45 : v 45 := u3x2 h.g55.c7395 (neg2 b377) (neg2 b208)
  have b230 : ¬ v 230 := u5x0 h.g31.c3954 b226 b227 b228 b229
  have b10 : v 10 := u5x1 h.g11.c1177 b6 (neg2 b70) (neg2 b71) b76
  have b15 : v 15 := u3x2 h.g46.c6552 (neg2 b275) (neg2 b220)
  have b9 : ¬ v 9 := u4x1 h.g1.c127 (neg2 b5) (neg2 b43) (neg2 b45)
  have b48 : ¬ v 48 := u4x3 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b331 : ¬ v 331 := u3x0 h.g51.c7014 (neg2 b208) b9
  have b16 : v 16 := u5x0 h.g44.c6172 b122 b48 b194 b230
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b67 : ¬ v 67 := u5x0 h.g51.c7025 b329 b330 b331 b332
  have b24 : ¬ v 24 := u4x3 h.g2.c203 (neg2 b3) (neg2 b16) (neg2 b17)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b283 : ¬ v 283 := u3x0 h.g47.c6618 (neg2 b220) b24
  have b40 : ¬ v 40 := u4x3 h.g3.c277 (neg2 b10) (neg2 b16) (neg2 b37)
  have b284 : v 284 := u5x4 h.g47.c6627 (neg2 b73) b281 b282 b283
  have b235 : v 235 := u5x4 h.g44.c6310 b24 b40 b48 (neg2 b220)
  exact u3x3 h.g47.c6622 (neg2 b284) (neg2 b235) b19

theorem d15738 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 267 ∨ v 43 ∨ ¬ v 72 ∨ v 155 ∨ v 119 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 106 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 378 ∨ v 376 ∨ v 85 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b267 : ¬ v 267 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b378 : ¬ v 378 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b121 : ¬ v 121 := u3x0 h.g23.c3252 (neg2 b72) b4
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b162 : ¬ v 162 := u3x0 h.g26.c3517 (neg2 b72) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b159 : ¬ v 159 := u2x0 h.g26.c3491 b85
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b5 : v 5 := u16x0 (d15735 v h) b42 b155 b119 b160 b196 b106 (neg2 b26) b19 b378 b376 b85 (neg2 b3) (neg2 b25) b118 (neg2 b225)
  have b163 : ¬ v 163 := u9x0 (d15728 v h) b42 b121 b162 b119 b160 b159 b118 b6
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b266 : ¬ v 266 := u2x0 h.g45.c6471 b163
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b265 : v 265 := u3x2 (d8057 v h) b266 b267
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b127 : v 127 := u2x1 h.g45.c6463 (neg2 b265)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  exact u5x5 h.g24.c3291 (neg2 b127) b123 b124 b125 b126

theorem d15739 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 72 ∨ v 155 ∨ v 119 ∨ v 160 ∨ v 196 ∨ v 124 ∨ v 106 ∨ v 74 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 41 ∨ ¬ v 3 ∨ ¬ v 25 ∨ v 81 ∨ ¬ v 225 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b72 : v 72 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b155 : ¬ v 155 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b119 : ¬ v 119 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b225 : v 225 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b1 : ¬ v 1 := u1x0 (d14330 v h) 
  have b6 : ¬ v 6 := u2x0 (d15672 v h) (neg2 b225)
  have b126 : ¬ v 126 := u3x0 h.g24.c3285 (neg2 b72) b6
  have b17 : v 17 := u2x0 (d14842 v h) (neg2 b225)
  have b18 : ¬ v 18 := u4x1 h.g4.c365 (neg2 b17) (neg2 b25) (neg2 b26)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b19 : ¬ v 19 := u4x1 h.g4.c366 (neg2 b17) (neg2 b25) (neg2 b27)
  have b378 : ¬ v 378 := u3x0 h.g55.c7399 (neg2 b225) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b123 : ¬ v 123 := u2x0 h.g23.c3259 b81
  have b199 : ¬ v 199 := u4x3 (d8512 v h) b41 b43 (neg2 b225)
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b42 : v 42 := u19x0 (d15738 v h) b267 b43 (neg2 b72) b155 b119 b160 b196 b124 b106 (neg2 b26) (neg2 b27) b378 b376 b85 (neg2 b3) (neg2 b25) b81 (neg2 b225)
  have b5 : v 5 := u16x0 (d15733 v h) (neg2 b42) b43 b155 b160 b196 b124 b106 b74 b18 (neg2 b26) b19 (neg2 b27) b41 b123 (neg2 b225)
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b156 : v 156 := u4x2 (d13114 v h) b4 (neg2 b72) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b275 : v 275 := u4x2 (d8250 v h) b1 (neg2 b225) b274
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b127 : ¬ v 127 := u5x0 h.g24.c3291 b123 b124 b125 b126
  exact u5x5 h.g35.c4447 b18 b127 b163 b199 b235

end Cached8101.EightSquare
