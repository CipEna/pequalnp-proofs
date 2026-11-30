import PEqualNP.Research.L_meta_8101.L_meta_8101_EightRup34

namespace Cached8101.EightSquare

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d18573 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 355 ∨ v 31 ∨ ¬ v 88 ∨ ¬ v 35 ∨ v 37 ∨ v 77 ∨ ¬ v 5 ∨ ¬ v 73 ∨ v 2 ∨ v 4 ∨ v 19 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 70 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b233 : v 233 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b79 : ¬ v 79 := u3x1 h.g31.c3975 (neg2 b233) b27
  have b87 : ¬ v 87 := u3x1 h.g31.c3977 (neg2 b233) b43
  have b78 : v 78 := u7x6 (d12455 v h) (neg2 b35) b79 b77 (neg2 b6) (neg2 b70) (neg2 b5)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b214 : ¬ v 214 := u3x0 h.g30.c3851 (neg2 b78) b31
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b13 : v 13 := u18x3 (d18570 v h) (neg2 b233) b355 b214 b31 (neg2 b88) (neg2 b35) b77 (neg2 b5) (neg2 b73) (neg2 b158) b19 (neg2 b6) b43 b27 (neg2 b70) b81 b18
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  exact u5x5 h.g15.c1822 b33 b37 b66 b39 b68

theorem d18574 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ v 179 ∨ v 251 ∨ v 215 ∨ ¬ v 35 ∨ ¬ v 5 ∨ v 178 ∨ ¬ v 6 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b251 : ¬ v 251 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b215 : ¬ v 215 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b14 : ¬ v 14 := u4x1 h.g3.c269 (neg2 b6) (neg2 b35) (neg2 b39)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  exact u7x7 (d11145 v h) b13 b214 b178 b250 b251 b215 b179

theorem d18575 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 88 ∨ ¬ v 35 ∨ v 37 ∨ v 10 ∨ v 85 ∨ v 77 ∨ ¬ v 5 ∨ v 178 ∨ ¬ v 73 ∨ ¬ v 34 ∨ v 2 ∨ v 4 ∨ ¬ v 26 ∨ v 19 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 70 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b80 : v 80 := u14x0 (d18572 v h) (neg2 b88) (neg2 b35) b77 (neg2 b5) (neg2 b73) (neg2 b158) b19 (neg2 b6) b43 b27 (neg2 b70) b81 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b215 : ¬ v 215 := u3x0 h.g30.c3859 (neg2 b80) b31
  have b251 : ¬ v 251 := u3x0 h.g33.c4091 (neg2 b80) b31
  have b179 : ¬ v 179 := u3x0 h.g27.c3627 (neg2 b80) b31
  have b180 : ¬ v 180 := u4x1 (d17200 v h) b85 b178 b179
  have b355 : ¬ v 355 := u2x0 h.g53.c7208 b180
  have b233 : ¬ v 233 := u18x0 (d18573 v h) b355 b31 (neg2 b88) (neg2 b35) b37 b77 (neg2 b5) (neg2 b73) b2 b4 b19 (neg2 b6) b43 b27 (neg2 b70) b33 b18
  have b39 : ¬ v 39 := u9x0 (d18574 v h) b179 b251 b215 (neg2 b35) (neg2 b5) b178 (neg2 b6) (neg2 b70)
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b40 : v 40 := u5x4 h.g15.c1824 b33 b37 b66 b39
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b11 : v 11 := u4x2 (d13565 v h) (neg2 b68) b4 b2
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b12 : ¬ v 12 := u4x3 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6)
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b79 : ¬ v 79 := u6x0 (d18435 v h) b15 b218 b184 b254 b32
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b78 : v 78 := u8x3 (d11854 v h) (neg2 b35) (neg2 b5) b79 b12 b10 (neg2 b6) (neg2 b40)
  have b125 : ¬ v 125 := u3x0 h.g24.c3280 (neg2 b87) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3745 (neg2 b87) b43
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  exact u12x12 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d18576 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 35 ∨ ¬ v 45 ∨ v 85 ∨ v 77 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 178 ∨ ¬ v 73 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 33 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b85 : ¬ v 85 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b31 : v 31 := u21x0 (d18575 v h) (neg2 b88) (neg2 b35) b37 b10 b85 b77 (neg2 b5) b178 (neg2 b73) (neg2 b34) b2 b4 (neg2 b26) b19 (neg2 b6) b43 b27 (neg2 b70) b33 b18
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c556 (neg2 b29) (neg2 b31) (neg2 b45)
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b180 : ¬ v 180 := u3x0 (d12719 v h) b14 b261
  have b215 : ¬ v 215 := u3x0 h.g30.c3861 (neg2 b88) b47
  have b143 : ¬ v 143 := u3x0 h.g25.c3396 (neg2 b88) b47
  have b251 : ¬ v 251 := u3x0 h.g33.c4093 (neg2 b88) b47
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d18577 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 42 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b73 : v 73 := u13x0 (d18567 v h) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b101 b74 b33 b76 (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b77 : ¬ v 77 := u5x1 h.g15.c1707 b27 b74 b75 b76
  have b85 : ¬ v 85 := u5x1 h.g18.c2276 b43 b74 b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b41 : ¬ v 41 := u4x2 h.g6.c536 (neg2 b25) (neg2 b29) (neg2 b45)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b88 : ¬ v 88 := u20x0 (d18576 v h) (neg2 b35) (neg2 b45) b85 b77 (neg2 b29) (neg2 b5) b178 (neg2 b73) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b33 (neg2 b3) b18
  have b157 : ¬ v 157 := u2x0 h.g25.c3482 b88
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b115 : ¬ v 115 := u3x0 h.g23.c3214 (neg2 b87) b41
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b84 : ¬ v 84 := u5x4 h.g15.c1817 b33 b37 b66 b67
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b32 : ¬ v 32 := u4x1 h.g6.c517 (neg2 b26) (neg2 b34) (neg2 b40)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b254 : ¬ v 254 := u3x0 h.g33.c4106 (neg2 b70) b16
  have b184 : ¬ v 184 := u3x0 (d12731 v h) b16 b261
  have b218 : ¬ v 218 := u3x0 h.g30.c3874 (neg2 b70) b16
  have b79 : ¬ v 79 := u6x0 (d18435 v h) b15 b218 b184 b254 b32
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g12.c1257 b10 (neg2 b70) b79 b16
  have b110 : v 110 := u5x3 (d16165 v h) b107 b111 b27 b106
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  exact u3x3 h.g22.c3172 (neg2 b110) (neg2 b82) b36

theorem d18578 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ ¬ v 35 ∨ v 42 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b73 : v 73 := u13x0 (d18567 v h) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b101 b74 b33 b76 (neg2 b3)
  have b75 : v 75 := u14x0 (d18577 v h) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b41 : ¬ v 41 := u4x2 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b46)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b178 : ¬ v 178 := u2x0 h.g27.c3615 b86
  have b77 : ¬ v 77 := u5x1 h.g15.c1713 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b45 : ¬ v 45 := u20x2 (d18576 v h) (neg2 b88) (neg2 b35) b85 b77 (neg2 b29) (neg2 b5) b178 (neg2 b73) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b33 (neg2 b3) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d18579 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 42 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b73 : v 73 := u13x0 (d18567 v h) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b101 b74 b33 b76 (neg2 b3)
  have b75 : v 75 := u14x0 (d18577 v h) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b31 : v 31 := u15x0 (d18578 v h) (neg2 b35) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b9 : ¬ v 9 := u4x1 h.g1.c99 (neg2 b5) (neg2 b35) (neg2 b37)
  have b124 : v 124 := u18x0 (d18558 v h) b68 (neg2 b37) (neg2 b31) (neg2 b158) (neg2 b88) b42 (neg2 b34) b233 b197 b125 (neg2 b73) (neg2 b26) b19 b43 (neg2 b25) b81 b18
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b45 : v 45 := u5x2 h.g40.c5197 b10 b122 b194 b230
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b78 : ¬ v 78 := u3x1 h.g23.c3271 (neg2 b124) b27
  have b21 : ¬ v 21 := u4x0 h.g5.c443 (neg2 b22) (neg2 b45) (neg2 b46)
  have b80 : v 80 := u8x0 (d12194 v h) (neg2 b5) b10 b14 b79 b78 (neg2 b70) (neg2 b6)
  have b206 : ¬ v 206 := u3x0 h.g29.c3800 (neg2 b75) b21
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b243 : ¬ v 243 := u3x0 h.g32.c4041 (neg2 b80) b29
  have b207 : ¬ v 207 := u3x0 h.g29.c3809 (neg2 b80) b29
  have b244 : ¬ v 244 := u5x2 (d17289 v h) b10 (neg2 b70) b243 b242
  have b208 : ¬ v 208 := u5x2 (d17241 v h) b10 (neg2 b70) b207 b206
  exact u4x4 h.g39.c5097 b136 b172 b208 b244

theorem d18580 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 35 ∨ v 116 ∨ ¬ v 88 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 160 ∨ ¬ v 73 ∨ ¬ v 34 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : ¬ v 31 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b116 : ¬ v 116 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b77 : ¬ v 77 := u5x1 h.g15.c1713 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b83 : ¬ v 83 := u5x3 h.g16.c1981 b35 b37 b74 b76
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b124 : v 124 := u12x7 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b196 b19 b81 b18
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b78 : ¬ v 78 := u3x1 h.g23.c3271 (neg2 b124) b27
  have b163 : v 163 := u7x1 (d16845 v h) b235 (neg2 b29) b199 (neg2 b26) (neg2 b34) (neg2 b25)
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d18581 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b73 : v 73 := u13x0 (d18567 v h) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b101 b74 b33 b76 (neg2 b3)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b5 : v 5 := u10x0 (d18568 v h) b42 (neg2 b34) b2 b4 (neg2 b26) (neg2 b25) b106 b33 b18
  have b75 : v 75 := u14x0 (d18577 v h) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b317 : ¬ v 317 := u2x0 h.g49.c6893 b176
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  have b23 : ¬ v 23 := u7x0 (d18448 v h) b230 b194 b122 (neg2 b22) (neg2 b17) (neg2 b3)
  have b41 : ¬ v 41 := u4x2 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b46)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b35 : ¬ v 35 := u14x0 (d18579 v h) b42 (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b31 : v 31 := u20x0 (d18580 v h) b35 b116 (neg2 b88) (neg2 b75) (neg2 b5) b160 (neg2 b73) (neg2 b34) (neg2 b158) (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b37 : v 37 := u5x1 h.g16.c1984 b35 b74 b39 b76
  have b29 : ¬ v 29 := u4x1 h.g6.c514 (neg2 b26) (neg2 b34) (neg2 b37)
  have b124 : v 124 := u18x0 (d18558 v h) b68 (neg2 b37) (neg2 b31) (neg2 b158) (neg2 b88) b42 (neg2 b34) b233 b197 b125 (neg2 b73) (neg2 b26) b19 b43 (neg2 b25) b81 b18
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b82 : v 82 := u2x1 h.g23.c3267 (neg2 b124)
  have b78 : ¬ v 78 := u3x1 h.g23.c3271 (neg2 b124) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b196 : ¬ v 196 := u3x0 h.g28.c3736 (neg2 b82) b35
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b127 : v 127 := u8x5 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b233 (neg2 b25)
  have b163 : v 163 := u5x2 h.g43.c5964 b23 b39 b199 b235
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b162 : v 162 := u6x4 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b160
  have b271 : v 271 := u5x2 (d17379 v h) (neg2 b127) b27 b272 b270
  have b80 : ¬ v 80 := u3x1 h.g26.c3519 (neg2 b162) b27
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b208 : ¬ v 208 := u3x1 h.g45.c6516 (neg2 b271) b29
  have b77 : v 77 := u6x2 (d15295 v h) b80 (neg2 b107) b27 (neg2 b5) (neg2 b6)
  have b318 : ¬ v 318 := u2x0 h.g49.c6901 b212
  have b287 : ¬ v 287 := u2x0 h.g47.c6644 b208
  have b248 : v 248 := u4x0 (d16985 v h) b317 b318 (neg2 b82)
  exact u6x6 (d16934 v h) (neg2 b248) b30 (neg2 b77) b286 b285 b287

theorem d18582 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 376 ∨ ¬ v 42 ∨ ¬ v 34 ∨ v 2 ∨ v 4 ∨ v 43 ∨ v 106 ∨ v 33 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b45 : v 45 := u5x1 (d17094 v h) (neg2 b244) (neg2 b88) b376 b377
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d18583 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 42 ∨ ¬ v 26 ∨ v 43 ∨ v 27 ∨ v 74 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  exact u4x4 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42) (neg2 b45)

theorem d18584 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ v 68 ∨ ¬ v 42 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 26 ∨ v 43 ∨ v 74 ∨ v 33 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d18585 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b2 : ¬ v 2 := u10x0 (d18564 v h) (neg2 b26) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b42 : v 42 := u13x0 (d18581 v h) (neg2 b34) b2 (neg2 b26) (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b75 : v 75 := u7x0 (d18583 v h) (neg2 b42) (neg2 b26) b43 b27 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b31 : ¬ v 31 := u10x0 (d18584 v h) b68 (neg2 b42) (neg2 b34) b66 (neg2 b26) b43 b74 b33 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d18586 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 235 ∨ v 199 ∨ ¬ v 204 ∨ ¬ v 163 ∨ v 292 ∨ v 365 ∨ v 309 ∨ v 337 ∨ v 42 ∨ v 19 ∨ v 43 ∨ v 106 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : ¬ v 292 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b309 : ¬ v 309 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b85 : v 85 := u9x8 (d15731 v h) b5 b86 b42 b199 b43 b106 b18 b19
  have b20 : v 20 := u9x5 (d9406 v h) b19 (neg2 b204) b365 b337 b309 (neg2 b235) (neg2 b163) b5
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b293 : v 293 := u5x3 (d16947 v h) b43 (neg2 b235) (neg2 b85) b292
  have b44 : ¬ v 44 := u4x3 h.g5.c423 (neg2 b17) (neg2 b20) (neg2 b41)
  exact u3x3 h.g47.c6698 (neg2 b293) (neg2 b204) b44

theorem d18587 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 235 ∨ ¬ v 204 ∨ v 282 ∨ v 281 ∨ v 78 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 70 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u5x1 h.g15.c1707 b27 b74 b75 b76
  have b73 : v 73 := u3x0 (d17353 v h) b106 b107
  have b80 : ¬ v 80 := u10x8 (d16167 v h) b107 b43 b27 b110 b106 (neg2 b70) b4 b26 b118
  have b283 : v 283 := u6x4 (d16926 v h) b19 (neg2 b235) (neg2 b73) b282 b281
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b8 : v 8 := u5x0 h.g11.c1207 b77 (neg2 b70) b14 b80
  have b20 : v 20 := u3x2 h.g47.c6615 (neg2 b283) (neg2 b204)
  exact u4x4 h.g2.c199 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d18588 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 261 ∨ v 42 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b5 : v 5 := u15x0 (d18586 v h) (neg2 b235) b199 (neg2 b204) (neg2 b163) b292 b365 b309 b337 b42 b19 b43 b106 (neg2 b17) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u18x0 (d18587 v h) b4 (neg2 b5) (neg2 b235) (neg2 b204) b282 b281 b78 b26 (neg2 b6) b43 b27 (neg2 b70) b74 b118 b76 (neg2 b17) (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b339 : v 339 := u6x4 (d17021 v h) b19 (neg2 b235) b337 b338 (neg2 b75)
  have b85 : v 85 := u10x1 (d18441 v h) (neg2 b261) b42 b161 b120 b4 b160 (neg2 b70) b118 b18
  have b216 : v 216 := u2x1 h.g51.c7075 (neg2 b339)
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b31 : v 31 := u3x2 h.g46.c6518 (neg2 b271) (neg2 b216)
  exact u4x4 h.g6.c538 (neg2 b25) (neg2 b31) (neg2 b41) (neg2 b47)

theorem d18589 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 42 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b309 : ¬ v 309 := u3x0 h.g49.c6829 (neg2 b122) b18
  have b365 : ¬ v 365 := u3x0 h.g54.c7293 (neg2 b122) b18
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b235 : v 235 := u5x4 h.g35.c4492 b18 (neg2 b122) b42 b199
  have b5 : v 5 := u15x0 (d18586 v h) (neg2 b235) b199 (neg2 b204) (neg2 b163) b292 b365 b309 b337 b42 b19 b43 b106 (neg2 b17) b18
  have b4 : v 4 := u13x0 (d18588 v h) (neg2 b261) b42 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  exact u4x4 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b4) (neg2 b6)

theorem d18590 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 87 ∨ ¬ v 267 ∨ ¬ v 35 ∨ v 345 ∨ v 86 ∨ v 82 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b377 : ¬ v 377 := u3x0 h.g55.c7393 (neg2 b199) b43
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b346 : ¬ v 346 := u2x0 h.g52.c7133 b216
  have b256 : v 256 := u4x0 (d17090 v h) (neg2 b88) b376 b377
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b95 : ¬ v 95 := u3x1 h.g23.c3216 (neg2 b115) b57
  have b40 : v 40 := u5x1 (d17037 v h) (neg2 b256) (neg2 b83) b346 b345
  have b255 : ¬ v 255 := u2x0 h.g33.c4112 b95
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  have b254 : v 254 := u4x2 (d17312 v h) b93 (neg2 b256) b255
  exact u3x3 h.g33.c4106 (neg2 b254) (neg2 b70) b16

theorem d18591 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 157 ∨ ¬ v 73 ∨ v 79 ∨ ¬ v 75 ∨ ¬ v 35 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 27 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : ¬ v 80 := u9x2 (d15426 v h) b18 b4 b101 b118 b111 b26 b27 b154
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b69 : ¬ v 69 := u5x1 h.g11.c1228 b8 (neg2 b70) b79 b80
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  exact u14x14 (d12246 v h) (neg2 b35) (neg2 b10) b80 (neg2 b22) (neg2 b2) b72 b79 b69 (neg2 b7) (neg2 b20) b76 b74 b78 (neg2 b6)

theorem d18592 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 42 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b261 : ¬ v 261 := u13x0 (d18589 v h) b42 (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b73 : v 73 := u16x0 (d18590 v h) b87 (neg2 b267) (neg2 b35) b345 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b4 : v 4 := u15x0 (d18591 v h) (neg2 b157) (neg2 b73) b79 (neg2 b75) (neg2 b35) (neg2 b2) b26 (neg2 b6) b27 b74 b118 b76 (neg2 b3) b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b230 : ¬ v 230 := u6x0 (d17026 v h) b18 b337 b338 b339 (neg2 b75)
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d18593 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 4 ∨ ¬ v 5 ∨ v 78 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b77 : ¬ v 77 := u5x1 h.g15.c1707 b27 b74 b75 b76
  have b80 : ¬ v 80 := u10x8 (d16167 v h) b107 b43 b27 b110 b106 (neg2 b70) b4 b26 b118
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b14 : ¬ v 14 := u9x0 (d17666 v h) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)
  have b8 : v 8 := u5x0 h.g12.c1252 b10 b78 b14 b80
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u8x2 (d12459 v h) (neg2 b51) (neg2 b8) b80 (neg2 b6) (neg2 b5) b78 b77
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d18594 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 125 ∨ v 345 ∨ v 266 ∨ v 86 ∨ v 82 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b125 : ¬ v 125 := fun z => rejected (Or.inr (Or.inl z))
  have b345 : ¬ v 345 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b87 : ¬ v 87 := u5x3 h.g18.c2252 b43 b73 b74 b76
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b115 : v 115 := u3x2 (d17104 v h) b82 b116
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b35 : v 35 := u5x0 h.g16.c1927 b73 b74 (neg2 b83) b76
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b267 : ¬ v 267 := u16x2 (d18590 v h) b73 b87 (neg2 b35) b345 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)
  exact u3x3 (d17361 v h) b127 b266 b267

theorem d18595 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u13x0 (d18589 v h) b42 (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b5 : v 5 := u12x0 (d18592 v h) b42 b34 (neg2 b2) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b73 : v 73 := u16x0 (d18594 v h) b125 b345 b266 b86 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b81 b76 (neg2 b17) (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d18596 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 285 ∨ v 111 ∨ ¬ v 73 ∨ ¬ v 75 ∨ v 47 ∨ ¬ v 13 ∨ v 127 ∨ v 82 ∨ v 78 ∨ v 26 ∨ v 27 ∨ ¬ v 25 ∨ v 118 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b23 : ¬ v 23 := u4x3 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b20)
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b235 : v 235 := u5x4 h.g43.c5928 b23 b127 b47 b199
  exact u6x6 (d16931 v h) b27 (neg2 b235) (neg2 b77) b286 b285 b287

theorem d18597 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b42 : v 42 := u11x0 (d18595 v h) b34 (neg2 b2) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b9 : ¬ v 9 := u4x1 h.g1.c122 (neg2 b2) (neg2 b42) (neg2 b45)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b285 : ¬ v 285 := u2x0 h.g47.c6628 b136
  have b261 : ¬ v 261 := u16x0 (d18596 v h) b285 b111 (neg2 b73) (neg2 b75) b47 (neg2 b13) b127 b82 b78 b26 b27 (neg2 b25) b118 (neg2 b17) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b235 : ¬ v 235 := u6x1 (d16926 v h) b19 (neg2 b73) b282 b283 b281
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b53 : ¬ v 53 := u4x3 h.g8.c710 (neg2 b42) (neg2 b45) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b51 : v 51 := u5x0 h.g19.c2634 b53 b74 b55 b76
  have b4 : ¬ v 4 := u4x0 h.g3.c316 (neg2 b6) (neg2 b50) (neg2 b51)
  have b157 : ¬ v 157 := u15x1 (d18591 v h) b4 (neg2 b73) b79 (neg2 b75) (neg2 b35) (neg2 b2) b26 (neg2 b6) b27 b74 b118 b76 (neg2 b3) b18
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18598 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 229 ∨ v 72 ∨ v 80 ∨ v 158 ∨ ¬ v 75 ∨ v 4 ∨ ¬ v 5 ∨ v 26 ∨ ¬ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b77 : v 77 := u6x2 (d15295 v h) b80 (neg2 b107) b27 (neg2 b5) (neg2 b6)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b226 : ¬ v 226 := u3x0 h.g31.c3926 (neg2 b77) b26
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b10 : v 10 := u8x2 (d12194 v h) b80 (neg2 b5) b14 b79 b78 (neg2 b70) (neg2 b6)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b38 : ¬ v 38 := u4x3 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d18599 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 75 ∨ v 4 ∨ ¬ v 5 ∨ v 34 ∨ v 26 ∨ ¬ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b73 : v 73 := u16x0 (d18598 v h) b229 b72 b80 b158 (neg2 b75) b4 (neg2 b5) b26 (neg2 b6) b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b36 : v 36 := u5x1 h.g38.c4989 b8 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  exact u4x4 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b36) (neg2 b38)

theorem d18600 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 4 ∨ ¬ v 5 ∨ v 34 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b158 : v 158 := u14x0 (d18599 v h) (neg2 b75) b4 (neg2 b5) b34 b26 (neg2 b6) b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b86 : v 86 := u16x4 (d18594 v h) b73 b125 b345 b266 b82 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b81 b76 (neg2 b17) (neg2 b3)
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u9x2 (d15426 v h) b18 b4 b101 b118 b111 b26 b27 b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b77 : v 77 := u6x2 (d15295 v h) b80 (neg2 b107) b27 (neg2 b5) (neg2 b6)
  have b198 : ¬ v 198 := u3x0 h.g29.c3753 (neg2 b88) b43
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u6x3 (d17228 v h) (neg2 b77) b27 b196 b198 b197
  have b235 : ¬ v 235 := u4x1 (d17273 v h) b93 b233 b234
  exact u5x5 h.g35.c4510 b18 b34 (neg2 b158) b199 b235

theorem d18601 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b5 : v 5 := u11x0 (d18597 v h) b34 (neg2 b2) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b158 : v 158 := u14x0 (d18599 v h) (neg2 b75) b4 (neg2 b5) b34 b26 (neg2 b6) b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b73 : v 73 := u14x0 (d18600 v h) b4 (neg2 b5) b34 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b121 : ¬ v 121 := u2x0 h.g23.c3250 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b194 : ¬ v 194 := u5x3 h.g35.c4513 b18 b34 (neg2 b158) b235
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b230 : ¬ v 230 := u6x0 (d17026 v h) b18 b337 b338 b339 (neg2 b75)
  have b46 : v 46 := u7x2 (d17702 v h) b122 b127 b235 b230 b12 b18
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d18602 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 111 ∨ ¬ v 75 ∨ v 4 ∨ ¬ v 13 ∨ v 127 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b111 : ¬ v 111 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b42 : v 42 := u13x2 (d18588 v h) b4 (neg2 b261) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  have b82 : v 82 := u16x8 (d18596 v h) (neg2 b261) b285 b111 (neg2 b73) (neg2 b75) b47 (neg2 b13) b127 b78 b26 b27 (neg2 b25) b118 (neg2 b17) b18
  have b37 : ¬ v 37 := u4x1 h.g7.c626 (neg2 b34) (neg2 b42) (neg2 b45)
  exact u5x5 h.g15.c1832 b33 b37 (neg2 b82) b39 (neg2 b84)

theorem d18603 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 42 ∨ ¬ v 199 ∨ ¬ v 35 ∨ ¬ v 13 ∨ v 127 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b50 : ¬ v 50 := u8x0 (d17415 v h) (neg2 b13) (neg2 b35) (neg2 b2) (neg2 b34) b74 b76 b73
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b348 : ¬ v 348 := u2x0 (d8078 v h) b41
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b235 : v 235 := u5x4 h.g35.c4471 b18 b127 b42 b50
  exact u7x7 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b199) (neg2 b235)

theorem d18604 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 158 ∨ v 79 ∨ ¬ v 75 ∨ v 4 ∨ ¬ v 35 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 27 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : ¬ v 157 := u15x1 (d18591 v h) b4 (neg2 b73) b79 (neg2 b75) (neg2 b35) (neg2 b2) b26 (neg2 b6) b27 b74 b118 b76 (neg2 b3) b18
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18605 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b34 : v 34 := u10x0 (d18601 v h) (neg2 b2) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b261 : ¬ v 261 := u18x0 (d18602 v h) b111 (neg2 b75) b4 (neg2 b13) b127 (neg2 b34) (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : ¬ v 73 := u15x0 (d18604 v h) (neg2 b158) b79 (neg2 b75) b4 (neg2 b35) (neg2 b2) b26 (neg2 b6) b27 b74 b118 b76 (neg2 b3) b18
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b42 : v 42 := u14x1 (d18603 v h) b73 (neg2 b199) (neg2 b35) (neg2 b13) b127 (neg2 b34) (neg2 b2) b43 b27 (neg2 b25) b74 b76 b18
  exact u4x4 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42) (neg2 b47)

theorem d18606 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 42 ∨ v 35 ∨ ¬ v 34 ∨ v 43 ∨ v 74 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d18607 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 75 ∨ v 35 ∨ v 4 ∨ ¬ v 34 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b42 : v 42 := u13x2 (d18588 v h) b4 (neg2 b261) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b286 : ¬ v 286 := u3x0 h.g47.c6639 (neg2 b163) b27
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b73 : v 73 := u7x0 (d18606 v h) (neg2 b42) b35 (neg2 b34) b43 b74 b76
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b160 : v 160 := u6x5 (d17173 v h) b19 (neg2 b73) (neg2 b163) b161 b162
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b30 : ¬ v 30 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b86 : v 86 := u2x1 h.g26.c3499 (neg2 b160)
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b212 : ¬ v 212 := u3x1 h.g46.c6517 (neg2 b271) b30
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b321 : ¬ v 321 := u2x0 h.g50.c6926 b212
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b248 : v 248 := u4x0 (d16992 v h) (neg2 b86) b320 b321
  have b79 : ¬ v 79 := u6x2 (d17030 v h) (neg2 b248) b30 b341 b342 b343
  have b77 : ¬ v 77 := u6x2 (d16934 v h) (neg2 b248) b30 b286 b285 b287
  exact u5x5 h.g11.c1210 b8 b77 b12 b79 b80

theorem d18608 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 42 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b87 : ¬ v 87 := u5x3 h.g18.c2252 b43 b73 b74 b76
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b226 : ¬ v 226 := u2x0 h.g31.c3922 b93
  have b154 : ¬ v 154 := u2x0 h.g25.c3458 b85
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b80 : ¬ v 80 := u9x2 (d15426 v h) b18 b4 b101 b118 b111 b26 b27 b154
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b10 : v 10 := u8x2 (d12194 v h) b80 (neg2 b5) b14 b79 b78 (neg2 b70) (neg2 b6)
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b20 : v 20 := u5x0 h.g13.c1493 b21 b78 (neg2 b75) b80
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b46 : ¬ v 46 := u4x3 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d18609 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b261 : ¬ v 261 := u15x0 (d18607 v h) (neg2 b75) b35 b4 (neg2 b34) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b73 : v 73 := u15x0 (d18608 v h) b42 (neg2 b5) (neg2 b34) (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d18610 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 8 ∨ v 80 ∨ v 35 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  exact u9x9 (d17666 v h) (neg2 b14) b77 b43 b35 (neg2 b5) b80 b78 b27 (neg2 b6)

theorem d18611 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b34 : v 34 := u10x0 (d18601 v h) (neg2 b2) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b5 : v 5 := u10x0 (d18605 v h) (neg2 b2) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u15x0 (d18607 v h) (neg2 b75) b35 b4 (neg2 b34) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b42 : v 42 := u14x0 (d18609 v h) (neg2 b5) (neg2 b34) (neg2 b2) b26 (neg2 b6) b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b73 : v 73 := u7x0 (d18606 v h) (neg2 b42) b35 (neg2 b34) b43 b74 b76
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : v 77 := u10x0 (d18610 v h) b8 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b107 : v 107 := u4x1 (d17357 v h) b106 (neg2 b77) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b83 : ¬ v 83 := u3x1 h.g22.c3147 (neg2 b107) b35
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b36 : ¬ v 36 := u4x3 h.g1.c93 (neg2 b2) (neg2 b7) (neg2 b34)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  have b82 : v 82 := u3x0 (d17104 v h) b116 b115
  have b37 : v 37 := u5x1 h.g17.c2068 b36 (neg2 b82) b79 b80
  have b45 : v 45 := u5x1 h.g18.c2384 b44 b78 b79 b80
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d18612 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ v 106 ∨ v 33 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u9x2 (d15426 v h) b18 b4 b101 b118 b111 b26 b27 b154
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b53 : ¬ v 53 := u4x3 h.g7.c654 (neg2 b34) (neg2 b37) (neg2 b50)
  have b10 : ¬ v 10 := u4x1 h.g3.c267 (neg2 b6) (neg2 b35) (neg2 b37)
  have b52 : v 52 := u5x0 h.g20.c2709 b53 b78 b79 b80
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  have b8 : v 8 := u5x0 h.g11.c1246 b10 b78 b79 b80
  exact u4x4 h.g3.c311 (neg2 b3) (neg2 b8) (neg2 b49) (neg2 b52)

theorem d18613 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 80 ∨ ¬ v 75 ∨ v 4 ∨ ¬ v 5 ∨ v 2 ∨ v 78 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b10 : v 10 := u8x2 (d12194 v h) b80 (neg2 b5) b14 b79 b78 (neg2 b70) (neg2 b6)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b20 : v 20 := u8x4 (d15247 v h) b80 b8 b78 (neg2 b70) b79 (neg2 b3) (neg2 b17)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b11 : ¬ v 11 := u4x1 h.g0.c48 (neg2 b7) (neg2 b20) (neg2 b22)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b13 : v 13 := u4x1 (d7868 v h) b72 b11 b2
  have b305 : ¬ v 305 := u2x0 h.g48.c6794 b140
  have b44 : ¬ v 44 := u4x2 h.g1.c133 (neg2 b7) (neg2 b13) (neg2 b47)
  have b230 : ¬ v 230 := u5x0 (d16371 v h) b305 b2 b4 b11
  have b194 : ¬ v 194 := u5x0 (d16369 v h) b305 b4 b11 b2
  exact u5x5 h.g38.c4953 b8 b122 b44 b194 b230

theorem d18614 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 8 ∨ v 12 ∨ ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 88 ∨ v 228 ∨ v 192 ∨ v 4 ∨ v 2 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g5.c440 (neg2 b20) (neg2 b22) (neg2 b44) (neg2 b46)

theorem d18615 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 8 ∨ v 12 ∨ v 80 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 6 ∨ v 27 ∨ v 74 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b77 : v 77 := u6x1 (d12346 v h) b80 (neg2 b5) (neg2 b6) (neg2 b35) b78
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b10 : v 10 := u5x1 h.g12.c1264 b8 b12 b79 b80
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b36 : ¬ v 36 := u4x3 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b35)
  exact u5x5 h.g17.c2059 b36 b37 b78 b79 b80

theorem d18616 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b75 : v 75 := u14x0 (d18593 v h) b4 (neg2 b5) b78 b26 (neg2 b6) b43 b27 (neg2 b25) (neg2 b70) b74 b118 b76 (neg2 b3)
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b73 : v 73 := u15x0 (d18613 v h) b80 (neg2 b75) b4 (neg2 b5) b2 b78 (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b42 : v 42 := u11x0 (d18614 v h) b8 b12 (neg2 b20) (neg2 b22) (neg2 b88) b228 b192 b4 b2 (neg2 b70)
  have b35 : ¬ v 35 := u10x0 (d18615 v h) b8 b12 b80 (neg2 b5) b78 (neg2 b6) b27 b74 b76
  have b77 : v 77 := u10x0 (d18610 v h) b8 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b41 : ¬ v 41 := u7x0 (d16043 v h) (neg2 b3) b78 (neg2 b70) b79 b80 (neg2 b17)
  have b11 : ¬ v 11 := u6x2 (d18416 v h) b111 b110 (neg2 b22) b112 (neg2 b73)
  have b67 : ¬ v 67 := u4x0 (d13487 v h) b4 b11 b2
  have b45 : v 45 := u5x1 h.g17.c2142 b41 b66 b67 (neg2 b88)
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42) (neg2 b45)

theorem d18617 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 122 ∨ v 226 ∨ v 190 ∨ v 154 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b57 : ¬ v 57 := u7x0 (d11907 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b87 : ¬ v 87 := u5x3 h.g18.c2252 b43 b73 b74 b76
  have b41 : ¬ v 41 := u7x2 (d11318 v h) b74 b43 b27 b76 b73 (neg2 b25)
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1927 b35 b73 b74 b76
  have b42 : ¬ v 42 := u7x1 (d18606 v h) b73 b35 (neg2 b34) b43 b74 b76
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b156 : ¬ v 156 := u2x0 h.g25.c3474 b87
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b116 : ¬ v 116 := u4x3 (d11926 v h) b41 b87 b86
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b94 : ¬ v 94 := u4x2 (d17110 v h) b116 b115 b57
  have b90 : ¬ v 90 := u4x2 (d17109 v h) b116 b115 b49
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b10 : v 10 := u8x2 (d12194 v h) b80 (neg2 b5) b14 b79 b78 (neg2 b70) (neg2 b6)
  have b230 : ¬ v 230 := u5x2 (d16901 v h) b94 b226 b228 b229
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b44 : v 44 := u5x2 h.g38.c4953 b8 b122 b194 b230
  exact u4x4 h.g7.c637 (neg2 b36) (neg2 b39) (neg2 b44) (neg2 b47)

theorem d18618 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 35 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 158 ∨ v 154 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ v 101 ∨ v 74 ∨ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b77 : ¬ v 77 := u5x1 h.g15.c1707 b27 b74 b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b8 : v 8 := u10x1 (d18610 v h) b77 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u8x2 (d12459 v h) (neg2 b51) (neg2 b8) b80 (neg2 b6) (neg2 b5) b78 b77
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d18619 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 2 ∨ v 26 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b4 : v 4 := u14x0 (d18616 v h) (neg2 b5) (neg2 b34) b2 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b75 : v 75 := u13x0 (d18618 v h) b35 (neg2 b5) (neg2 b34) (neg2 b158) b154 b26 (neg2 b6) b43 b27 b101 b74 b76
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b73 : v 73 := u17x0 (d18617 v h) (neg2 b4) (neg2 b5) (neg2 b34) b122 b226 b190 b154 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : v 77 := u10x0 (d18610 v h) b8 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b79 : ¬ v 79 := u5x3 h.g15.c1710 b27 (neg2 b77) b74 b76
  have b31 : v 31 := u5x3 h.g15.c1713 b27 (neg2 b77) b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b10 : v 10 := u5x1 h.g12.c1255 b8 (neg2 b70) b79 b80
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b7 : v 7 := u4x0 (d17369 v h) b110 b111 b112
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b36 : v 36 := u5x0 h.g17.c2059 b37 b78 b79 b80
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b13 : ¬ v 13 := u4x1 h.g1.c105 (neg2 b7) (neg2 b36) (neg2 b39)
  have b72 : ¬ v 72 := u4x2 (d13824 v h) b14 b13 (neg2 b70)
  have b22 : v 22 := u5x2 h.g13.c1430 b18 b21 (neg2 b75) b72
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  exact u6x6 (d18416 v h) b111 b110 (neg2 b11) (neg2 b22) b112 (neg2 b73)

theorem d18620 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 6 ∨ v 189 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b9 : ¬ v 9 := u4x1 h.g0.c15 (neg2 b5) (neg2 b6) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g40.c5170 b9 b37 b45 b189 b225

theorem d18621 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 10 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 35 ∨ ¬ v 5 ∨ v 78 ∨ ¬ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 70 ∨ v 74 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : v 77 := u10x0 (d18610 v h) b8 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b79 : v 79 := u5x3 h.g11.c1246 b8 b10 b78 b80
  exact u5x5 h.g15.c1710 b27 (neg2 b77) b74 (neg2 b79) b76

theorem d18622 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b26 : ¬ v 26 := u9x0 (d18585 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b2 : ¬ v 2 := u9x0 (d18611 v h) (neg2 b6) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b190 : ¬ v 190 := u2x0 (d7953 v h) b2
  have b226 : ¬ v 226 := u2x0 (d7960 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b5 : v 5 := u11x0 (d18612 v h) b2 b26 (neg2 b6) b43 b27 b106 b33 b189 (neg2 b3) b18
  have b4 : v 4 := u14x0 (d18616 v h) (neg2 b5) (neg2 b34) b2 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b73 : v 73 := u17x0 (d18617 v h) (neg2 b4) (neg2 b5) (neg2 b34) b122 b226 b190 b154 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b76 (neg2 b3) b18
  have b75 : v 75 := u13x0 (d18618 v h) b35 (neg2 b5) (neg2 b34) (neg2 b158) b154 b26 (neg2 b6) b43 b27 b101 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b157 : ¬ v 157 := u14x0 (d18619 v h) (neg2 b5) (neg2 b34) b2 b26 (neg2 b6) b43 b27 (neg2 b25) b74 b33 b76 (neg2 b3) b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b196 : ¬ v 196 := u3x0 h.g28.c3737 (neg2 b86) b43
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b124 : ¬ v 124 := u3x0 h.g23.c3272 (neg2 b86) b43
  have b10 : ¬ v 10 := u7x0 (d18620 v h) (neg2 b42) (neg2 b4) (neg2 b5) (neg2 b34) (neg2 b6) b189
  have b80 : v 80 := u15x0 (d18621 v h) b10 (neg2 b75) (neg2 b73) b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b127 : ¬ v 127 := u5x1 (d17113 v h) b81 b124 b125 b126
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g35.c4456 b18 b127 (neg2 b158) b199 b235

theorem d18623 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 14 ∨ v 43 ∨ v 74 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  exact u4x4 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d18624 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b87 : ¬ v 87 := u3x1 h.g22.c3148 (neg2 b107) b43
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b42 : ¬ v 42 := u8x0 (d18547 v h) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b85 : ¬ v 85 := u6x0 (d18623 v h) (neg2 b14) b43 b74 b76 (neg2 b3)
  have b88 : v 88 := u4x3 h.g17.c2086 b85 b86 b87
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d18625 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ v 4 ∨ v 26 ∨ ¬ v 107 ∨ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b121 : v 121 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b69 : v 69 := u7x4 (d12372 v h) b72 b18 b71 b26 (neg2 b17) (neg2 b25)
  have b77 : v 77 := u4x0 (d17368 v h) b110 b111 b112
  exact u7x7 (d16846 v h) (neg2 b77) b6 (neg2 b70) b74 b27 (neg2 b69) b76

theorem d18626 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 13 ∨ v 127 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b230 : v 230 := u5x4 h.g37.c4712 b6 b122 b43 (neg2 b199)
  have b235 : ¬ v 235 := u5x4 h.g37.c4713 b6 b122 b43 (neg2 b199)
  have b50 : v 50 := u5x3 h.g35.c4454 b18 b127 b163 (neg2 b230)
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b132 : v 132 := u4x0 (d17377 v h) b271 b272 b270
  have b23 : v 23 := u5x0 h.g43.c5916 b127 b163 b55 b235
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b20 : ¬ v 20 := u4x2 h.g0.c49 (neg2 b7) (neg2 b13) (neg2 b23)
  have b52 : ¬ v 52 := u4x3 h.g1.c149 (neg2 b2) (neg2 b7) (neg2 b50)
  exact u5x5 h.g39.c5022 b20 b127 b163 b52 b235

theorem d18627 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 122 ∨ v 26 ∨ ¬ v 107 ∨ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b121 : ¬ v 121 := u11x0 (d18625 v h) b4 b26 (neg2 b107) b6 b27 (neg2 b25) b74 b76 (neg2 b17) b18
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d18628 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u12x0 (d18624 v h) (neg2 b2) b5 b6 b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b122 : v 122 := u9x0 (d18626 v h) b26 (neg2 b2) (neg2 b13) b127 b6 b43 b27 b18
  have b4 : v 4 := u12x0 (d18627 v h) (neg2 b122) b26 (neg2 b107) b6 b27 (neg2 b25) b74 b118 b76 (neg2 b17) b18
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b69 : ¬ v 69 := u5x1 h.g11.c1144 b6 b74 b14 b76
  have b73 : v 73 := u5x1 h.g10.c1126 b6 (neg2 b70) b14 b76
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b142 : ¬ v 142 := u3x0 h.g25.c3385 (neg2 b70) b14
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b178 : ¬ v 178 := u3x0 h.g27.c3617 (neg2 b70) b14
  have b72 : v 72 := u7x0 (d12372 v h) b18 b71 b26 b69 (neg2 b17) (neg2 b25)
  have b29 : ¬ v 29 := u4x3 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25)
  have b251 : ¬ v 251 := u3x0 h.g32.c4089 (neg2 b72) b14
  have b215 : ¬ v 215 := u3x0 h.g30.c3857 (neg2 b72) b14
  have b143 : ¬ v 143 := u3x0 h.g25.c3393 (neg2 b72) b14
  have b179 : ¬ v 179 := u3x0 h.g27.c3625 (neg2 b72) b14
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b23 : ¬ v 23 := u4x1 h.g4.c370 (neg2 b17) (neg2 b25) (neg2 b31)
  have b252 : ¬ v 252 := u5x2 (d17308 v h) b23 (neg2 b73) b251 b250
  have b216 : ¬ v 216 := u5x2 (d17261 v h) b23 (neg2 b73) b214 b215
  have b180 : ¬ v 180 := u5x2 (d17205 v h) b23 (neg2 b73) b178 b179
  exact u4x4 h.g42.c5747 b144 b180 b216 b252

theorem d18629 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 6 ∨ v 18 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b2 : ¬ v 2 := u11x0 (d18628 v h) b5 b6 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b266 : v 266 := u5x2 (d18515 v h) b5 b43 b2 b6
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : ¬ v 158 := u3x1 h.g45.c6473 (neg2 b266) b18
  exact u2x2 (d12718 v h) b261 b158

theorem d18630 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d18631 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 42 ∨ v 158 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 73 ∨ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 101 ∨ v 81 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b19 : v 19 := u12x5 (d18550 v h) b42 b34 (neg2 b75) (neg2 b73) (neg2 b26) b43 (neg2 b25) b101 b81 (neg2 b3) b18
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  exact u4x4 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35) (neg2 b38)

theorem d18632 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 162 ∨ ¬ v 163 ∨ v 160 ∨ v 43 ∨ v 27 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b162 : ¬ v 162 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3511 (neg2 b79) b27
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b85 : v 85 := u5x0 (d17169 v h) (neg2 b163) b161 b162 b160
  exact u4x4 (d17358 v h) b106 b107 (neg2 b85) b43

theorem d18633 (v : Nat → Prop) (h : Inputs v) : v 85 ∨ v 234 ∨ v 35 ∨ v 88 ∨ v 348 ∨ v 376 ∨ v 86 ∨ v 42 ∨ v 320 ∨ ¬ v 163 ∨ v 127 ∨ ¬ v 26 ∨ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b85 : ¬ v 85 := fun z => rejected (Or.inl z)
  have b234 : ¬ v 234 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : ¬ v 376 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b320 : ¬ v 320 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : v 163 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b87 : v 87 := u4x2 h.g17.c2086 b85 b86 b88
  have b235 : v 235 := u12x1 (d18371 v h) b42 (neg2 b163) b35 b127 b376 b348 b320 b85 b43 b6 b18
  have b233 : ¬ v 233 := u3x0 h.g31.c3977 (neg2 b87) b43
  have b199 : ¬ v 199 := u7x5 (d9101 v h) b43 b376 b348 b320 b85 (neg2 b235)
  exact u8x8 (d15844 v h) b42 b234 b199 (neg2 b26) b18 b127 b233 (neg2 b25)

theorem d18634 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 158 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b140 : ¬ v 140 := u3x1 h.g45.c6435 (neg2 b261) b12
  have b320 : ¬ v 320 := u2x0 h.g50.c6918 b140
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b376 : ¬ v 376 := u3x0 h.g55.c7384 (neg2 b122) b42
  have b348 : ¬ v 348 := u3x0 h.g52.c7152 (neg2 b122) b42
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b34 : v 34 := u13x0 (d18631 v h) b42 b158 (neg2 b75) (neg2 b26) (neg2 b73) b6 b43 (neg2 b25) b101 b81 (neg2 b3) b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b85 : v 85 := u16x0 (d18633 v h) b234 b35 b88 b348 b376 b86 b42 b320 (neg2 b163) b127 (neg2 b26) b6 b43 (neg2 b25) b18
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b107 : v 107 := u4x1 (d17358 v h) b106 (neg2 b85) b43
  have b14 : ¬ v 14 := u6x1 (d18623 v h) (neg2 b85) b43 b74 b76 (neg2 b3)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b69 : ¬ v 69 := u5x1 h.g11.c1144 b6 b74 b14 b76
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d18635 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 235 ∨ v 199 ∨ ¬ v 42 ∨ v 127 ∨ ¬ v 26 ∨ ¬ v 25 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d18636 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 42 ∨ ¬ v 266 ∨ v 281 ∨ ¬ v 261 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b266 : v 266 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b376 : ¬ v 376 := u2x0 (d8085 v h) b41
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b162 : v 162 := u5x3 (d17169 v h) b85 (neg2 b163) b161 b160
  have b88 : v 88 := u2x1 h.g26.c3515 (neg2 b162)
  have b234 : ¬ v 234 := u3x0 h.g31.c3985 (neg2 b88) b43
  have b199 : ¬ v 199 := u13x0 (d18467 v h) (neg2 b88) (neg2 b163) b305 b281 b376 b43 (neg2 b73) b19 b6 (neg2 b70) (neg2 b17) (neg2 b3)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b29 : ¬ v 29 := u8x0 (d18635 v h) b235 b199 (neg2 b42) b127 (neg2 b26) (neg2 b25) (neg2 b17)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b144 : v 144 := u13x2 (d18551 v h) (neg2 b31) (neg2 b266) b127 b235 (neg2 b88) (neg2 b42) (neg2 b2) (neg2 b26) (neg2 b25) (neg2 b70) (neg2 b17) (neg2 b3)
  exact u3x3 h.g45.c6436 (neg2 b261) (neg2 b144) b14

theorem d18637 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 19 ∨ v 12 ∨ ¬ v 22 ∨ ¬ v 84 ∨ v 158 ∨ v 228 ∨ v 192 ∨ v 4 ∨ ¬ v 2 ∨ v 190 ∨ v 226 ∨ ¬ v 5 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g4.c408 (neg2 b19) (neg2 b22) (neg2 b35)
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g41.c5558 b12 b38 b158 b194 b230

theorem d18638 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b6 : ¬ v 6 := u8x0 (d18622 v h) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u10x0 (d18629 v h) b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b42 : v 42 := u15x0 (d18634 v h) b158 (neg2 b75) (neg2 b26) (neg2 b2) (neg2 b73) (neg2 b5) b6 b43 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b41 : ¬ v 41 := u4x2 h.g6.c533 (neg2 b25) (neg2 b26) (neg2 b42)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b19 : v 19 := u17x0 (d18636 v h) (neg2 b42) (neg2 b266) b281 (neg2 b261) (neg2 b75) (neg2 b26) (neg2 b2) b6 b43 b27 (neg2 b25) (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)
  have b35 : ¬ v 35 := u14x0 (d18637 v h) (neg2 b19) b12 (neg2 b22) (neg2 b84) b158 b228 b192 b4 (neg2 b2) b190 b226 (neg2 b5) (neg2 b70)
  have b162 : ¬ v 162 := u3x0 h.g26.c3520 (neg2 b84) b35
  have b161 : v 161 := u5x2 (d17169 v h) b85 (neg2 b163) b162 b160
  have b87 : v 87 := u2x1 h.g26.c3507 (neg2 b161)
  have b45 : v 45 := u5x1 h.g18.c2306 b43 b74 (neg2 b87) b76
  have b29 : ¬ v 29 := u4x1 h.g6.c542 (neg2 b26) (neg2 b42) (neg2 b45)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b34 : ¬ v 34 := u6x2 (d18563 v h) (neg2 b31) (neg2 b42) (neg2 b2) (neg2 b26) b189
  have b229 : ¬ v 229 := u3x0 h.g31.c3951 (neg2 b84) b34
  have b193 : ¬ v 193 := u3x0 h.g28.c3719 (neg2 b84) b34
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u5x5 h.g37.c4745 b6 b35 b158 b194 b230

theorem d18639 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 88 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 4 ∨ v 190 ∨ v 226 ∨ v 6 ∨ v 43 ∨ ¬ v 70 ∨ v 118 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b88 : v 88 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b121 : ¬ v 121 := u3x0 h.g23.c3255 (neg2 b88) b42
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b229 : ¬ v 229 := u3x0 h.g31.c3952 (neg2 b88) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g36.c4709 b6 b122 b43 b194 b230

theorem d18640 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 122 ∨ ¬ v 157 ∨ v 192 ∨ v 4 ∨ ¬ v 2 ∨ v 190 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b51 : v 51 := u5x3 h.g37.c4715 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b193 : v 193 := u6x5 (d16896 v h) b4 (neg2 b70) (neg2 b194) b190 b192
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  exact u2x2 h.g28.c3714 (neg2 b193) b92

theorem d18641 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 158 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 4 ∨ ¬ v 2 ∨ v 154 ∨ v 190 ∨ v 226 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ ¬ v 70 ∨ v 118 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b230 : v 230 := u11x0 (d18640 v h) b122 (neg2 b157) b192 b4 (neg2 b2) b190 (neg2 b5) b6 b43 (neg2 b70)
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b58 : v 58 := u8x2 (d17414 v h) (neg2 b96) b154 b4 b118 b156 b120 (neg2 b70)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b194 : v 194 := u5x3 h.g37.c4711 b6 b122 b43 b59
  have b127 : v 127 := u5x1 h.g35.c4451 b18 b163 (neg2 b194) (neg2 b230)
  have b307 : ¬ v 307 := u3x0 h.g48.c6812 (neg2 b194) b4
  have b305 : ¬ v 305 := u3x0 h.g48.c6797 (neg2 b127) b6
  exact u6x6 (d16969 v h) b4 (neg2 b158) b308 b305 b307 (neg2 b70)

theorem d18642 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b6 : ¬ v 6 := u8x0 (d18622 v h) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u10x0 (d18629 v h) b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b158 : v 158 := u10x0 (d18638 v h) (neg2 b26) (neg2 b2) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b122 : v 122 := u17x0 (d18641 v h) (neg2 b158) b156 b228 b192 b120 b4 (neg2 b2) b154 b190 b226 (neg2 b5) b6 b43 (neg2 b70) b118 b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b305 : ¬ v 305 := u3x0 h.g48.c6796 (neg2 b122) b4
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b34 : v 34 := u3x2 h.g26.c3487 (neg2 b157) (neg2 b84)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b230 : v 230 := u5x4 h.g37.c4766 b6 b35 b43 (neg2 b199)
  exact u3x3 h.g48.c6820 (neg2 b308) (neg2 b230) b4

theorem d18643 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  exact u4x4 h.g2.c228 (neg2 b3) (neg2 b10) (neg2 b25) (neg2 b29)

theorem d18644 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 122 ∨ v 26 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b107 : ¬ v 107 := u12x3 (d18627 v h) b4 (neg2 b122) b26 b6 b27 (neg2 b25) b74 b118 b76 (neg2 b17) b18
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b69 : ¬ v 69 := u4x3 (d17356 v h) b106 b107 b6
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  exact u4x4 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b25) (neg2 b30)

theorem d18645 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ ¬ v 4 ∨ v 158 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 106 ∨ v 118 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b160 : ¬ v 160 := u3x0 h.g26.c3501 (neg2 b70) b6
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b58 : v 58 := u5x1 (d8903 v h) b18 (neg2 b266) b199 b42
  have b230 : ¬ v 230 := u5x4 h.g35.c4493 b18 (neg2 b122) b42 b199
  have b57 : ¬ v 57 := u4x2 h.g4.c337 (neg2 b3) (neg2 b4) (neg2 b58)
  have b35 : v 35 := u5x1 h.g37.c4745 b6 b158 b194 b230
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b88 : ¬ v 88 := u3x1 h.g23.c3255 (neg2 b121) b42
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b162 : ¬ v 162 := u2x0 h.g26.c3515 b88
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b7 : ¬ v 7 := u8x0 (d12902 v h) b57 b8 (neg2 b261) (neg2 b5) (neg2 b58) b27 (neg2 b20)
  have b79 : ¬ v 79 := u7x0 (d18632 v h) b162 (neg2 b163) b160 b43 b27 b106
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  exact u2x2 h.g22.c3176 (neg2 b111) b79

theorem d18646 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ ¬ v 4 ∨ ¬ v 261 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 6 ∨ v 43 ∨ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b261 : v 261 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  exact u13x13 (d18483 v h) (neg2 b261) b233 b197 b161 (neg2 b4) b43 (neg2 b73) b19 b6 b74 b76 (neg2 b3) b18

theorem d18647 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 19 ∨ v 194 ∨ ¬ v 204 ∨ v 342 ∨ v 158 ∨ v 26 ∨ ¬ v 2 ∨ v 120 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 5 ∨ ¬ v 25 ∨ v 101 ∨ v 118 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b7 : ¬ v 7 := u4x1 h.g0.c42 (neg2 b5) (neg2 b19) (neg2 b20)
  have b36 : ¬ v 36 := u4x3 h.g4.c406 (neg2 b19) (neg2 b20) (neg2 b35)
  have b111 : v 111 := u4x2 (d17369 v h) b7 b110 b112
  have b230 : v 230 := u5x4 h.g38.c4989 b8 b36 b158 b194
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  exact u6x6 (d17033 v h) b26 (neg2 b230) (neg2 b79) b341 b342 b343

theorem d18648 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b127 : ¬ v 127 := u3x1 h.g45.c6432 (neg2 b261) b6
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b270 : ¬ v 270 := u3x0 h.g45.c6507 (neg2 b163) b27
  have b342 : ¬ v 342 := u3x0 h.g52.c7103 (neg2 b163) b27
  have b271 : v 271 := u5x2 (d17383 v h) b26 (neg2 b122) b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b194 : ¬ v 194 := u3x1 h.g45.c6514 (neg2 b271) b26
  have b4 : v 4 := u13x0 (d18644 v h) (neg2 b122) b26 (neg2 b75) (neg2 b73) b6 b27 (neg2 b25) b74 b118 b76 (neg2 b17) b18
  have b42 : v 42 := u15x0 (d18645 v h) (neg2 b4) b158 b26 (neg2 b2) (neg2 b75) (neg2 b73) (neg2 b5) b6 b43 b27 b106 b118 (neg2 b3) b18
  have b19 : v 19 := u11x0 (d18646 v h) (neg2 b4) (neg2 b261) (neg2 b75) (neg2 b73) b6 b43 b74 b76 (neg2 b3) b18
  have b35 : ¬ v 35 := u17x0 (d18647 v h) (neg2 b19) b194 (neg2 b204) b342 b158 b26 (neg2 b2) b120 (neg2 b75) (neg2 b73) (neg2 b5) (neg2 b25) b101 b118 (neg2 b17) (neg2 b3)
  have b235 : ¬ v 235 := u5x4 h.g37.c4764 b6 b35 b43 b194
  have b14 : ¬ v 14 := u8x0 (d18482 v h) (neg2 b42) b235 b199 b127 (neg2 b4) (neg2 b17) (neg2 b3)
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b21 : ¬ v 21 := u4x3 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b17)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g40.c5278 b21 b127 b45 b199 b235

theorem d18649 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 158 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 118 ∨ v 76 ∨ ¬ v 17 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b122 : ¬ v 122 := u13x1 (d18644 v h) b4 b26 (neg2 b75) (neg2 b73) b6 b27 (neg2 b25) b74 b118 b76 (neg2 b17) b18
  exact u17x17 (d18641 v h) b122 (neg2 b158) b156 b228 b192 b120 b4 (neg2 b2) b154 b190 b226 (neg2 b5) b6 b43 (neg2 b70) b118 b18

theorem d18650 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 42 ∨ v 34 ∨ v 122 ∨ ¬ v 158 ∨ v 6 ∨ v 43 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b349 : ¬ v 349 := u3x0 h.g52.c7160 (neg2 b194) b42
  have b321 : ¬ v 321 := u3x0 h.g50.c6928 (neg2 b194) b42
  have b377 : ¬ v 377 := u3x0 h.g55.c7392 (neg2 b194) b42
  have b293 : ¬ v 293 := u3x0 h.g47.c6696 (neg2 b194) b42
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  exact u7x7 (d9144 v h) (neg2 b235) b293 b321 b349 b377 (neg2 b127) b43

theorem d18652 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 122 ∨ v 270 ∨ v 266 ∨ v 26 ∨ v 6 ∨ v 43 ∨ v 27 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  exact u5x5 (d17379 v h) (neg2 b127) b27 b271 b272 b270

theorem d18653 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 122 ∨ ¬ v 158 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b194 : ¬ v 194 := u5x3 h.g36.c4595 b26 b34 (neg2 b158) (neg2 b230)
  have b204 : v 204 := u5x3 h.g36.c4592 b26 b34 (neg2 b158) (neg2 b230)
  have b199 : v 199 := u5x3 h.g35.c4511 b18 b34 (neg2 b158) (neg2 b230)
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b132 : v 132 := u4x0 (d17377 v h) b271 b272 b270
  have b355 : ¬ v 355 := u3x0 h.g53.c7210 (neg2 b158) b58
  have b327 : ¬ v 327 := u3x0 h.g50.c6978 (neg2 b158) b58
  have b383 : ¬ v 383 := u3x0 h.g56.c7442 (neg2 b158) b58
  have b299 : ¬ v 299 := u3x0 h.g48.c6746 (neg2 b158) b58
  have b7 : v 7 := u2x1 (d8049 v h) (neg2 b132)
  have b60 : v 60 := u7x5 (d10550 v h) (neg2 b132) b327 b299 b383 b355 (neg2 b204)
  exact u4x4 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59) (neg2 b60)

theorem d18654 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 8 ∨ v 28 ∨ v 80 ∨ ¬ v 230 ∨ v 270 ∨ v 342 ∨ v 286 ∨ v 26 ∨ v 27 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inl z))
  have b28 : ¬ v 28 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b285 : ¬ v 285 := u3x0 h.g47.c6631 (neg2 b127) b27
  have b341 : ¬ v 341 := u3x0 h.g52.c7095 (neg2 b127) b27
  have b271 : v 271 := u5x2 (d17379 v h) (neg2 b127) b27 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b287 : ¬ v 287 := u3x0 h.g47.c6648 (neg2 b204) b28
  have b79 : ¬ v 79 := u6x2 (d17033 v h) b26 (neg2 b230) b341 b342 b343
  have b77 : ¬ v 77 := u6x2 (d16935 v h) b26 (neg2 b230) b286 b285 b287
  exact u5x5 h.g11.c1201 b8 b77 (neg2 b70) b79 b80

theorem d18655 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 122 ∨ ¬ v 4 ∨ ¬ v 158 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 101 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b34 : v 34 := u10x0 (d18653 v h) b122 (neg2 b158) b26 (neg2 b2) (neg2 b5) b6 b43 b27 b18
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b229 : v 229 := u5x4 (d16901 v h) b94 b226 (neg2 b230) b228
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b80 : ¬ v 80 := u3x1 h.g31.c3950 (neg2 b229) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3489 (neg2 b96) b58
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b41 : ¬ v 41 := u4x2 h.g3.c281 (neg2 b3) (neg2 b4) (neg2 b42)
  have b320 : ¬ v 320 := u2x0 (d8071 v h) b41
  have b127 : ¬ v 127 := u11x0 (d18654 v h) b8 b28 b80 (neg2 b230) b270 b342 b286 b26 b27 (neg2 b70)
  have b13 : ¬ v 13 := u9x3 (d18626 v h) b122 b26 (neg2 b2) b127 b6 b43 b27 b18
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b7 : v 7 := u4x3 (d7904 v h) b80 b13 b78
  have b321 : ¬ v 321 := u3x0 h.g50.c6929 (neg2 b199) b43
  have b240 : v 240 := u5x4 h.g38.c4829 b27 b35 b168 (neg2 b199)
  have b44 : ¬ v 44 := u4x3 h.g1.c121 (neg2 b2) (neg2 b7) (neg2 b42)
  exact u5x5 (d16995 v h) (neg2 b240) b44 (neg2 b86) b320 b321

theorem d18656 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 4 ∨ ¬ v 158 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 101 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b194 : v 194 := u16x0 (d18655 v h) b122 (neg2 b4) (neg2 b158) b26 (neg2 b2) (neg2 b75) (neg2 b73) (neg2 b5) b6 b43 b27 (neg2 b25) b101 (neg2 b3) b18
  have b127 : v 127 := u5x1 h.g35.c4451 b18 b163 (neg2 b194) (neg2 b230)
  have b271 : ¬ v 271 := u3x0 h.g45.c6514 (neg2 b194) b26
  exact u5x5 (d17379 v h) (neg2 b127) b27 b271 b272 b270

theorem d18657 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b6 : ¬ v 6 := u8x0 (d18622 v h) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b5 : v 5 := u10x0 (d18629 v h) b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b26 : ¬ v 26 := u9x0 (d18642 v h) (neg2 b2) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b158 : v 158 := u13x0 (d18648 v h) b26 (neg2 b2) (neg2 b5) b6 b43 b27 (neg2 b25) b74 b118 b76 (neg2 b3) b18
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b4 : v 4 := u16x0 (d18649 v h) (neg2 b158) b26 (neg2 b2) (neg2 b75) (neg2 b73) (neg2 b5) b6 b43 b27 (neg2 b25) b74 b118 b76 (neg2 b17) b18
  have b122 : v 122 := u15x0 (d18656 v h) (neg2 b4) (neg2 b158) b26 (neg2 b2) (neg2 b75) (neg2 b73) (neg2 b5) b6 b43 b27 (neg2 b25) b101 (neg2 b3) b18
  have b341 : ¬ v 341 := u3x0 h.g52.c7094 (neg2 b122) b26
  have b285 : ¬ v 285 := u3x0 h.g47.c6630 (neg2 b122) b26
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b287 : ¬ v 287 := u3x0 h.g47.c6647 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b272 : v 272 := u5x3 (d17383 v h) b26 (neg2 b122) b271 b270
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b35 : v 35 := u5x1 h.g37.c4763 b6 b43 b194 b230
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b77 : ¬ v 77 := u6x2 (d16933 v h) (neg2 b240) b28 b286 b285 b287
  have b79 : ¬ v 79 := u6x2 (d17029 v h) (neg2 b240) b28 b341 b342 b343
  exact u5x5 h.g11.c1201 b8 b77 (neg2 b70) b79 b80

theorem d18658 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ v 2 ∨ v 156 ∨ v 228 ∨ v 192 ∨ v 120 ∨ v 154 ∨ v 190 ∨ v 226 ∨ v 6 ∨ v 43 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 ∨ v 33 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b190 : ¬ v 190 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b42 : v 42 := u12x0 (d18639 v h) (neg2 b88) b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118
  have b31 : ¬ v 31 := u10x0 (d18584 v h) b68 (neg2 b42) (neg2 b34) b66 (neg2 b26) b43 b74 b33 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d18659 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 230 ∨ v 26 ∨ v 2 ∨ ¬ v 75 ∨ ¬ v 73 ∨ ¬ v 5 ∨ v 6 ∨ v 43 ∨ ¬ v 25 ∨ v 74 ∨ v 81 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b19 : v 19 := u13x5 (d18510 v h) b43 b4 (neg2 b158) (neg2 b73) b26 b6 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b11 : ¬ v 11 := u4x1 h.g0.c44 (neg2 b5) (neg2 b19) (neg2 b22)
  have b140 : ¬ v 140 := u2x0 (d8051 v h) b11
  have b305 : v 305 := u5x1 (d16371 v h) (neg2 b230) b2 b4 b11
  exact u2x2 h.g48.c6794 (neg2 b305) b140

theorem d18660 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 235 ∨ ¬ v 208 ∨ ¬ v 230 ∨ v 270 ∨ v 342 ∨ v 286 ∨ v 78 ∨ v 26 ∨ v 163 ∨ ¬ v 75 ∨ ¬ v 73 ∨ v 27 ∨ ¬ v 25 ∨ ¬ v 70 ∨ v 74 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b235 : ¬ v 235 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b270 : ¬ v 270 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b20 : v 20 := u5x0 h.g13.c1466 (neg2 b73) b78 (neg2 b75) b80
  have b28 : ¬ v 28 := u4x3 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b25)
  have b8 : ¬ v 8 := u4x1 h.g2.c199 (neg2 b3) (neg2 b17) (neg2 b20)
  have b127 : ¬ v 127 := u11x0 (d18654 v h) b8 b28 b80 (neg2 b230) b270 b342 b286 b26 b27 (neg2 b70)
  have b21 : v 21 := u5x0 h.g40.c5263 b127 b163 (neg2 b208) b235
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b79 : v 79 := u5x3 h.g11.c1246 b8 b10 b78 b80
  exact u5x5 h.g15.c1737 b27 b29 b74 (neg2 b79) b76

theorem d18661 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ v 6 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 17 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c200 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b25)
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  exact u4x4 h.g2.c230 (neg2 b3) (neg2 b14) (neg2 b25) (neg2 b31)

theorem d18662 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b6 : ¬ v 6 := u8x0 (d18622 v h) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b5 : v 5 := u10x0 (d18629 v h) b6 b18 b43 b27 (neg2 b25) b74 b81 b76 (neg2 b3)
  have b73 : v 73 := u7x0 (d18630 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b75 : v 75 := u7x0 (d18643 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b3)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b2 : ¬ v 2 := u8x0 (d18657 v h) b43 (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b261 : ¬ v 261 := u2x0 h.g45.c6430 b122
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b34 : v 34 := u5x1 h.g34.c4429 b2 (neg2 b158) b189 b225
  have b26 : ¬ v 26 := u19x0 (d18658 v h) (neg2 b34) b2 b156 b228 b192 b120 b154 b190 b226 b6 b43 b27 (neg2 b25) (neg2 b70) b74 b33 b76 (neg2 b3)
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b286 : ¬ v 286 := u3x0 h.g47.c6638 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b235 : ¬ v 235 := u5x4 h.g36.c4710 b6 b122 b43 b194
  have b4 : v 4 := u15x0 (d18659 v h) (neg2 b230) b26 b2 (neg2 b75) (neg2 b73) (neg2 b5) b6 b43 (neg2 b25) b74 b81 b76 (neg2 b3) b18
  have b80 : v 80 := u19x0 (d18660 v h) b235 (neg2 b208) (neg2 b230) b270 b342 b286 b78 b26 b163 (neg2 b75) (neg2 b73) b27 (neg2 b25) (neg2 b70) b74 b76 (neg2 b17) (neg2 b3)
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b94 : v 94 := u5x0 (d16901 v h) b226 (neg2 b230) b228 b229
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b58 : v 58 := u3x0 (d12738 v h) b101 (neg2 b94)
  have b21 : ¬ v 21 := u8x0 (d18661 v h) b6 b27 (neg2 b25) b74 b76 (neg2 b17) (neg2 b3)
  have b37 : v 37 := u5x1 h.g40.c5317 b21 b163 (neg2 b208) b235
  have b10 : ¬ v 10 := u4x1 h.g3.c262 (neg2 b4) (neg2 b34) (neg2 b37)
  have b45 : ¬ v 45 := u4x3 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b42)
  have b61 : ¬ v 61 := u4x3 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b58)
  exact u5x5 h.g40.c5202 b10 b122 b45 (neg2 b208) b61

theorem d18663 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 122 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 74 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b50 : ¬ v 50 := u7x0 (d18542 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b58 : ¬ v 58 := u7x0 (d18543 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  exact u5x5 h.g35.c4500 b18 (neg2 b122) b42 b50 b58

theorem d18664 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ v 230 ∨ v 12 ∨ v 10 ∨ ¬ v 35 ∨ v 67 ∨ v 158 ∨ v 41 ∨ ¬ v 6 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : ¬ v 194 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b41 : ¬ v 41 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b38 : v 38 := u5x1 h.g41.c5558 b12 b158 b194 b230
  have b37 : v 37 := u5x1 h.g40.c5233 b10 b158 b194 b230
  have b46 : ¬ v 46 := u4x3 h.g7.c632 (neg2 b35) (neg2 b38) (neg2 b43)
  have b45 : ¬ v 45 := u4x3 h.g7.c631 (neg2 b35) (neg2 b37) (neg2 b43)
  have b48 : v 48 := u5x4 h.g17.c2161 b41 b45 b46 b67
  have b16 : ¬ v 16 := u4x1 h.g3.c298 (neg2 b6) (neg2 b43) (neg2 b48)
  have b40 : ¬ v 40 := u4x1 h.g7.c634 (neg2 b35) (neg2 b43) (neg2 b48)
  exact u5x5 h.g44.c6208 b16 b40 b158 b194 b230

theorem d18665 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 21 ∨ ¬ v 73 ∨ ¬ v 75 ∨ v 282 ∨ v 338 ∨ v 281 ∨ v 337 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b283 : ¬ v 283 := u3x0 h.g46.c6613 (neg2 b194) b18
  have b244 : ¬ v 244 := u6x0 (d17025 v h) b21 b337 b338 b339 (neg2 b75)
  exact u5x5 (d16922 v h) b244 (neg2 b73) b282 b283 b281

theorem d18666 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 72 ∨ v 158 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inl z))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b75 : v 75 := u9x0 (d18663 v h) (neg2 b122) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b267 : ¬ v 267 := u2x0 (d12724 v h) (neg2 b261)
  have b266 : v 266 := u4x0 (d17366 v h) b267 (neg2 b122) b18
  have b163 : v 163 := u2x1 h.g45.c6471 (neg2 b266)
  have b282 : ¬ v 282 := u3x0 h.g46.c6606 (neg2 b163) b19
  have b338 : ¬ v 338 := u3x0 h.g51.c7070 (neg2 b163) b19
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7061 (neg2 b122) b18
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4673 b5 (neg2 b163) b189 b225
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b230 : v 230 := u10x1 (d18664 v h) b194 b12 b10 (neg2 b35) b67 b158 b41 (neg2 b6) (neg2 b43)
  have b339 : v 339 := u6x4 (d17026 v h) (neg2 b230) b18 b337 b338 (neg2 b75)
  have b283 : v 283 := u6x4 (d16928 v h) (neg2 b230) b18 (neg2 b73) b282 b281
  have b208 : ¬ v 208 := u3x1 h.g51.c7080 (neg2 b339) b21
  exact u2x2 h.g46.c6611 (neg2 b283) b208

theorem d18667 (v : Nat → Prop) (h : Inputs v) : v 158 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 25 ∨ v 33 ∨ v 76 ∨ v 189 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b158 : ¬ v 158 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c225 (neg2 b3) (neg2 b25) (neg2 b26)
  have b43 : v 43 := u7x0 (d18662 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b85 : ¬ v 85 := u2x0 (d7929 v h) b41
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b19 : ¬ v 19 := u4x3 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b17)
  have b27 : ¬ v 27 := u7x0 (d18526 v h) (neg2 b25) b33 b76 b189 (neg2 b3) b18
  have b74 : ¬ v 74 := u6x0 (d18413 v h) b33 b76 b189 (neg2 b3) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : v 261 := u2x0 (d12718 v h) b158
  have b122 : v 122 := u2x1 h.g45.c6430 (neg2 b261)
  have b75 : v 75 := u9x0 (d18663 v h) (neg2 b122) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b161 : ¬ v 161 := u3x0 h.g26.c3510 (neg2 b75) b19
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b72 : ¬ v 72 := u3x1 h.g23.c3252 (neg2 b121) b4
  have b5 : v 5 := u14x0 (d18666 v h) b72 b158 (neg2 b26) (neg2 b2) (neg2 b6) (neg2 b43) b27 (neg2 b25) b74 b76 b189 (neg2 b3) b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b160 : v 160 := u10x6 (d18441 v h) (neg2 b261) b85 b42 b161 b120 b4 (neg2 b70) b118 b18
  exact u2x2 h.g26.c3499 (neg2 b160) b86

theorem d18668 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 43 ∨ v 27 ∨ v 74 ∨ v 76 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b50 : ¬ v 50 := u7x0 (d18542 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b58 : ¬ v 58 := u7x0 (d18543 v h) (neg2 b29) b75 (neg2 b2) (neg2 b26) b74 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b34 : v 34 := u5x1 h.g35.c4527 b18 b42 b50 b58
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  exact u5x5 h.g16.c1978 b35 b37 b74 b75 b76

theorem d18669 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 261 ∨ v 72 ∨ ¬ v 75 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ ¬ v 25 ∨ v 74 ∨ v 76 ∨ ¬ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inl z))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b17 : v 17 := u3x0 (d18120 v h) (neg2 b3) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b303 : ¬ v 303 := u3x0 h.g48.c6780 (neg2 b199) b5
  have b22 : v 22 := u5x2 h.g12.c1403 b18 (neg2 b73) (neg2 b75) b72
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b25) (neg2 b29)
  have b21 : ¬ v 21 := u4x1 h.g4.c368 (neg2 b17) (neg2 b25) (neg2 b29)
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b12 : ¬ v 12 := u4x1 h.g2.c201 (neg2 b3) (neg2 b17) (neg2 b22)
  have b172 : ¬ v 172 := u3x0 (d12729 v h) b10 b261
  have b242 : ¬ v 242 := u3x0 h.g32.c4032 (neg2 b75) b21
  have b208 : ¬ v 208 := u3x1 h.g45.c6483 (neg2 b267) b21
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b244 : v 244 := u4x3 h.g39.c5097 b136 b172 b208
  have b302 : ¬ v 302 := u2x0 h.g48.c6769 b176
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b66 : ¬ v 66 := u5x2 (d16958 v h) (neg2 b244) b9 b302 b303
  have b243 : v 243 := u5x3 (d17289 v h) b10 (neg2 b70) (neg2 b244) b242
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b68 : ¬ v 68 := u3x1 h.g32.c4038 (neg2 b243) b9
  have b49 : ¬ v 49 := u4x2 h.g6.c561 (neg2 b25) (neg2 b26) (neg2 b50)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d18670 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ v 178 ∨ v 193 ∨ v 122 ∨ ¬ v 157 ∨ v 192 ∨ ¬ v 158 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 43 ∨ v 27 ∨ ¬ v 25 ∨ v 101 ∨ v 74 ∨ v 76 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b178 : ¬ v 178 := fun z => rejected (Or.inr (Or.inl z))
  have b193 : ¬ v 193 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b192 : ¬ v 192 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : v 25 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b41 : ¬ v 41 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b43)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b116 : ¬ v 116 := u3x0 h.g23.c3222 (neg2 b88) b41
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : v 107 := u3x2 (d17353 v h) b73 b106
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b49 : ¬ v 49 := u7x0 (d11908 v h) b74 b76 (neg2 b6) (neg2 b3) b73 (neg2 b25)
  have b14 : ¬ v 14 := u4x1 h.g2.c230 (neg2 b3) (neg2 b25) (neg2 b31)
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b50 : ¬ v 50 := u7x0 (d18527 v h) (neg2 b31) b73 (neg2 b2) (neg2 b26) b74 b76
  have b89 : ¬ v 89 := u2x0 (d7930 v h) b49
  have b230 : ¬ v 230 := u4x1 (d9959 v h) b50 b49 (neg2 b158)
  have b214 : ¬ v 214 := u3x0 h.g30.c3849 (neg2 b70) b14
  have b250 : ¬ v 250 := u3x0 h.g32.c4081 (neg2 b70) b14
  have b68 : ¬ v 68 := u5x0 (d16820 v h) b13 b250 b178 b214
  have b90 : ¬ v 90 := u3x2 (d12737 v h) b50 b101
  have b92 : ¬ v 92 := u3x1 h.g26.c3488 (neg2 b157) b50
  have b190 : ¬ v 190 := u2x0 h.g28.c3690 b89
  have b194 : ¬ v 194 := u5x1 (d16894 v h) b90 b190 b192 b193
  have b91 : v 91 := u4x2 h.g19.c2411 b89 b90 b92
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b115 : ¬ v 115 := u3x0 h.g23.c3215 (neg2 b91) b49
  have b55 : ¬ v 55 := u4x3 h.g8.c717 (neg2 b43) (neg2 b47) (neg2 b51)
  have b66 : ¬ v 66 := u3x0 (d16321 v h) b116 b115
  have b53 : v 53 := u5x1 h.g19.c2472 b49 b66 b55 b68
  have b10 : ¬ v 10 := u4x1 h.g3.c323 (neg2 b6) (neg2 b51) (neg2 b53)
  have b45 : ¬ v 45 := u4x1 h.g8.c715 (neg2 b43) (neg2 b51) (neg2 b53)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d18672 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ v 194 ∨ v 230 ∨ ¬ v 5 ∨ v 122 ∨ ¬ v 6 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  exact u5x5 h.g40.c5197 b10 b122 b45 b194 b230

theorem d18673 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 281 ∨ v 23 ∨ ¬ v 73 ∨ ¬ v 157 ∨ ¬ v 75 ∨ v 266 ∨ v 282 ∨ v 338 ∨ v 19 ∨ v 101 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inl z))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b338 : ¬ v 338 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b126 : ¬ v 126 := u2x0 h.g24.c3283 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b127 : ¬ v 127 := u6x2 (d17117 v h) b19 (neg2 b73) b124 b125 b126
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b339 : ¬ v 339 := u3x0 h.g51.c7078 (neg2 b199) b19
  have b252 : ¬ v 252 := u6x0 (d16923 v h) b23 (neg2 b73) b282 b283 b281
  exact u5x5 (d17020 v h) b252 b337 b338 b339 (neg2 b75)

theorem d18674 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 144 ∨ v 180 ∨ v 281 ∨ v 23 ∨ ¬ v 73 ∨ v 282 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b267 : v 267 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b144 : ¬ v 144 := fun z => rejected (Or.inr (Or.inl z))
  have b180 : ¬ v 180 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b216 : ¬ v 216 := u3x1 h.g45.c6485 (neg2 b267) b23
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  exact u6x6 (d16923 v h) (neg2 b252) b23 (neg2 b73) b282 b283 b281

theorem d18676 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 271 ∨ ¬ v 275 := by
  apply Classical.byContradiction
  intro rejected
  have b343 : v 343 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b271 : v 271 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  have b216 : v 216 := u2x1 h.g52.c7108 (neg2 b343)
  have b28 : v 28 := u3x2 h.g52.c7112 (neg2 b343) (neg2 b204)
  have b31 : v 31 := u3x2 h.g46.c6518 (neg2 b271) (neg2 b216)
  have b13 : v 13 := u3x2 h.g46.c6551 (neg2 b275) (neg2 b216)
  exact u4x4 h.g0.c77 (neg2 b7) (neg2 b13) (neg2 b28) (neg2 b31)

theorem d18677 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 2 ∨ v 6 ∨ v 27 ∨ v 43 ∨ v 266 ∨ ¬ v 158 ∨ v 25 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b370 : ¬ v 370 := u3x0 h.g54.c7334 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b7 : v 7 := u3x2 h.g46.c6549 (neg2 b275) (neg2 b204)
  have b60 : ¬ v 60 := u4x3 h.g2.c182 (neg2 b5) (neg2 b7) (neg2 b59)
  have b343 : ¬ v 343 := u3x0 (d18676 v h) (neg2 b271) (neg2 b275)
  have b79 : ¬ v 79 := u6x2 (d17033 v h) b26 (neg2 b230) b341 b342 b343
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b64 : v 64 := u5x4 h.g21.c2982 b60 b77 b78 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b15 : ¬ v 15 := u4x1 h.g2.c186 (neg2 b5) (neg2 b59) (neg2 b64)
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b220 : ¬ v 220 := u3x1 h.g46.c6552 (neg2 b275) b15
  have b371 : v 371 := u6x2 (d17082 v h) b26 (neg2 b230) b369 (neg2 b80) b370
  exact u2x2 h.g54.c7340 (neg2 b371) b220

theorem d18678 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 9 ∨ v 4 ∨ ¬ v 45 ∨ ¬ v 10 ∨ ¬ v 5 ∨ v 2 ∨ v 6 ∨ v 43 ∨ v 305 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : v 45 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b305 : ¬ v 305 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b11 : v 11 := u5x4 (d16371 v h) (neg2 b230) b305 b2 b4
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b62 : v 62 := u5x4 h.g41.c5524 b12 b122 b46 b194
  exact u4x4 h.g2.c184 (neg2 b5) (neg2 b11) (neg2 b59) (neg2 b62)

theorem d18679 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 26 ∨ ¬ v 5 ∨ v 2 ∨ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b230 : ¬ v 230 := u10x0 (d18678 v h) (neg2 b9) b4 (neg2 b45) (neg2 b10) (neg2 b5) b2 b6 b43 b305
  have b51 : v 51 := u5x3 h.g37.c4715 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b308 : v 308 := u5x3 (d9995 v h) b4 (neg2 b194) b305 b2
  have b11 : v 11 := u5x3 (d16369 v h) (neg2 b194) b305 b4 b2
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b46 : ¬ v 46 := u4x3 h.g1.c135 (neg2 b9) (neg2 b11) (neg2 b45)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b54 : ¬ v 54 := u4x3 h.g1.c156 (neg2 b5) (neg2 b11) (neg2 b51)
  exact u5x5 h.g42.c5583 b12 b38 b46 b54 (neg2 b248)

theorem d18680 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 230 ∨ ¬ v 75 ∨ v 2 ∨ v 6 ∨ v 43 ∨ v 81 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  have b11 : v 11 := u5x4 (d16371 v h) (neg2 b230) b305 b2 b4
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b127 : v 127 := u5x1 h.g35.c4457 b18 (neg2 b158) b199 (neg2 b230)
  exact u5x5 (d17113 v h) b81 (neg2 b127) b124 b125 b126

theorem d18681 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 4 ∨ ¬ v 59 ∨ ¬ v 275 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 2 ∨ v 27 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b9 : v 9 := u7x1 (d14345 v h) (neg2 b275) (neg2 b10) b225 b153 b2 (neg2 b4)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b61 : ¬ v 61 := u4x3 h.g2.c183 (neg2 b5) (neg2 b9) (neg2 b59)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b168 : v 168 := u5x2 h.g41.c5400 b29 b37 (neg2 b208) b61
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  have b8 : v 8 := u3x1 (d12732 v h) b261 (neg2 b168)
  have b11 : ¬ v 11 := u5x4 (d14363 v h) b3 b2 (neg2 b4) (neg2 b68)
  have b7 : v 7 := u4x1 (d7917 v h) b79 (neg2 b68) b11
  exact u4x4 h.g0.c19 (neg2 b7) (neg2 b9) (neg2 b8) (neg2 b10)

theorem d18682 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 2 ∨ v 6 ∨ v 27 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b59 : v 59 := u5x4 h.g37.c4711 b6 b122 b43 b194
  have b4 : v 4 := u10x0 (d18680 v h) (neg2 b230) (neg2 b75) b2 b6 b43 b81 b3 (neg2 b70) b18
  have b10 : ¬ v 10 := u13x0 (d18681 v h) (neg2 b4) (neg2 b59) (neg2 b275) (neg2 b26) (neg2 b34) (neg2 b5) b2 b27 b33 b76 b3 b74
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1168 b6 b10 b74 b76
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b31 : ¬ v 31 := u4x3 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b68 : ¬ v 68 := u5x3 (d14363 v h) b3 b2 (neg2 b4) (neg2 b11)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d18683 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 127 ∨ ¬ v 194 ∨ ¬ v 75 ∨ ¬ v 5 ∨ v 2 ∨ v 124 ∨ v 43 ∨ v 81 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b194 : v 194 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b11 : v 11 := u5x3 (d16369 v h) (neg2 b194) b305 b4 b2
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b19 : ¬ v 19 := u4x2 h.g0.c44 (neg2 b5) (neg2 b11) (neg2 b22)
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  exact u5x5 (d17113 v h) b81 (neg2 b127) b124 b125 b126

theorem d18684 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 73 ∨ ¬ v 4 ∨ ¬ v 244 ∨ ¬ v 127 ∨ v 199 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 5 ∨ v 66 ∨ v 163 ∨ v 124 ∨ v 27 ∨ v 189 ∨ v 33 ∨ v 76 ∨ v 153 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b21 : v 21 := u5x0 h.g40.c5315 b37 b163 b199 (neg2 b244)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b19 : ¬ v 19 := u4x2 h.g0.c43 (neg2 b5) (neg2 b9) (neg2 b21)
  have b84 : ¬ v 84 := u5x4 h.g15.c1823 b33 b37 b66 b39
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b126 : v 126 := u6x5 (d17117 v h) b19 (neg2 b73) (neg2 b127) b124 b125
  exact u2x2 h.g24.c3283 (neg2 b126) b84

theorem d18685 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 4 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 2 ∨ v 6 ∨ v 27 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b71 : ¬ v 71 := u5x3 h.g11.c1168 b6 b10 b74 b76
  have b11 : v 11 := u4x3 (d7862 v h) b72 b71 b2
  have b31 : ¬ v 31 := u4x3 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26)
  have b39 : ¬ v 39 := u4x3 h.g3.c264 (neg2 b4) (neg2 b14) (neg2 b34)
  have b68 : ¬ v 68 := u5x3 (d14363 v h) b3 b2 (neg2 b4) (neg2 b11)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b37 : v 37 := u5x1 h.g15.c1822 b33 b66 b39 b68
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d18686 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b26 : v 26 := u9x0 (d18677 v h) b2 b6 b27 b43 b266 (neg2 b158) b25 b101
  have b75 : v 75 := u11x0 (d18679 v h) (neg2 b26) (neg2 b5) b2 b6 b27 b189 b43 b76 b3 b74
  have b230 : ¬ v 230 := u13x0 (d18682 v h) (neg2 b75) (neg2 b26) (neg2 b34) b2 b6 b27 b43 b33 b76 b3 b74 b18
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b275 : ¬ v 275 := u3x0 h.g46.c6547 (neg2 b194) b2
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b4 : v 4 := u12x0 (d18683 v h) (neg2 b127) (neg2 b194) (neg2 b75) (neg2 b5) b2 b124 b43 b81 b3 (neg2 b70) b18
  have b10 : v 10 := u11x0 (d18685 v h) (neg2 b4) (neg2 b26) (neg2 b34) b2 b6 b27 b33 b76 b3 b74
  have b29 : ¬ v 29 := u4x3 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26)
  have b73 : ¬ v 73 := u19x1 (d18684 v h) (neg2 b10) (neg2 b4) (neg2 b244) (neg2 b127) b199 (neg2 b75) (neg2 b26) (neg2 b34) (neg2 b5) b66 b163 b124 b27 b189 b33 b76 b153 b74
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  exact u4x4 h.g2.c236 (neg2 b4) (neg2 b14) (neg2 b26) (neg2 b31)

theorem d18687 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ v 26 ∨ ¬ v 2 ∨ v 6 ∨ v 27 ∨ v 43 ∨ v 118 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : v 230 := u8x0 (d18652 v h) b122 b270 b266 b26 b6 b43 b27
  have b272 : ¬ v 272 := u3x0 h.g46.c6522 (neg2 b230) b26
  have b271 : v 271 := u4x1 (d17376 v h) b25 b272 b270
  have b204 : v 204 := u2x1 h.g45.c6512 (neg2 b271)
  have b199 : ¬ v 199 := u3x1 h.g45.c6515 (neg2 b271) b27
  have b127 : v 127 := u5x1 h.g35.c4457 b18 (neg2 b158) b199 (neg2 b230)
  have b34 : v 34 := u5x1 h.g35.c4502 b18 b163 b199 (neg2 b230)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b343 : v 343 := u6x5 (d17033 v h) b26 (neg2 b230) (neg2 b79) b341 b342
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b4 : v 4 := u17x6 (d18641 v h) b122 (neg2 b158) b156 b228 b192 b120 (neg2 b2) b154 b190 b226 (neg2 b5) b6 b43 (neg2 b70) b118 b18
  have b28 : v 28 := u3x2 h.g52.c7112 (neg2 b343) (neg2 b204)
  have b75 : v 75 := u8x0 (d18480 v h) (neg2 b4) b43 (neg2 b2) b26 b6 b74 b76
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  exact u4x4 h.g4.c384 (neg2 b20) (neg2 b22) (neg2 b28) (neg2 b30)

theorem d18688 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ ¬ v 240 ∨ v 343 ∨ v 307 ∨ v 110 ∨ v 26 ∨ ¬ v 2 ∨ v 6 ∨ v 27 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 341 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : ¬ v 75 := fun z => rejected (Or.inl z)
  have b240 : v 240 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b107 : ¬ v 107 := u2x0 h.g22.c3143 b75
  have b10 : v 10 := u5x1 h.g11.c1165 b6 b74 b75 b76
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b4 : ¬ v 4 := u8x1 (d18480 v h) b75 b43 (neg2 b2) b26 b6 b74 b76
  have b111 : v 111 := u5x1 (d16165 v h) b107 b27 b110 b106
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b8 : v 8 := u3x2 h.g48.c6822 (neg2 b308) (neg2 b240)
  have b28 : v 28 := u6x1 (d17029 v h) (neg2 b240) (neg2 b79) b341 b342 b343
  exact u4x4 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b28) (neg2 b29)

theorem d18690 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 75 ∨ v 127 ∨ ¬ v 272 ∨ v 343 ∨ v 281 ∨ v 342 ∨ v 78 ∨ v 163 ∨ v 27 ∨ v 76 ∨ v 282 ∨ v 25 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : v 272 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b343 : ¬ v 343 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b281 : ¬ v 281 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b342 : ¬ v 342 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b235 : ¬ v 235 := u3x1 h.g46.c6523 (neg2 b272) b27
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b29 : v 29 := u5x1 h.g15.c1737 b27 b74 (neg2 b79) b76
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b252 : v 252 := u5x0 (d17027 v h) (neg2 b79) b341 b342 b343
  have b28 : v 28 := u6x1 (d17029 v h) (neg2 b240) (neg2 b79) b341 b342 b343
  have b31 : v 31 := u3x2 h.g46.c6526 (neg2 b272) (neg2 b252)
  have b21 : ¬ v 21 := u4x1 h.g4.c383 (neg2 b20) (neg2 b28) (neg2 b29)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b28) (neg2 b31)
  have b208 : ¬ v 208 := u5x3 h.g40.c5263 b21 b127 b163 b235
  have b283 : v 283 := u6x4 (d16923 v h) (neg2 b252) b23 (neg2 b73) b282 b281
  exact u2x2 h.g46.c6611 (neg2 b283) b208

theorem d18691 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ ¬ v 2 ∨ v 6 ∨ v 27 ∨ v 43 ∨ v 118 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b342 : ¬ v 342 := u3x0 h.g52.c7102 (neg2 b158) b26
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b122 : v 122 := u12x0 (d18687 v h) b26 (neg2 b2) b6 b27 b43 b118 b76 b3 b25 b74 b18
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b343 : ¬ v 343 := u3x0 h.g52.c7111 (neg2 b199) b27
  have b272 : v 272 := u5x3 (d17383 v h) b26 (neg2 b122) b271 b270
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b235 : ¬ v 235 := u3x1 h.g46.c6523 (neg2 b272) b27
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b50 : v 50 := u5x3 h.g35.c4489 b18 (neg2 b122) (neg2 b158) b235
  have b35 : v 35 := u5x1 h.g37.c4763 b6 b43 b194 b230
  have b127 : ¬ v 127 := u5x1 h.g37.c4739 b6 b43 (neg2 b199) b230
  have b75 : v 75 := u15x0 (d18688 v h) (neg2 b240) b343 b307 b110 b26 (neg2 b2) b6 b27 b43 b76 b3 b341 (neg2 b70) b74
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b80 : v 80 := u14x0 (d18690 v h) (neg2 b75) b127 (neg2 b272) b343 b281 b342 b78 b163 b27 b76 b282 b25 b74
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b82 : v 82 := u5x0 (d16880 v h) (neg2 b122) b121 b120 b118
  have b34 : v 34 := u3x0 (d12727 v h) b101 (neg2 b82)
  have b5 : ¬ v 5 := u4x1 h.g1.c92 (neg2 b2) (neg2 b34) (neg2 b35)
  have b51 : ¬ v 51 := u4x3 h.g7.c652 (neg2 b34) (neg2 b35) (neg2 b50)
  exact u6x6 (d8516 v h) (neg2 b70) b6 b198 b51 (neg2 b199) b5

theorem d18692 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 189 ∨ v 76 ∨ v 153 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b29 : ¬ v 29 := u7x0 (d9232 v h) b189 b225 b153 (neg2 b34) (neg2 b26) (neg2 b2)
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18693 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 307 ∨ ¬ v 230 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b308 : ¬ v 308 := u3x0 h.g48.c6820 (neg2 b230) b4
  exact u6x6 (d16969 v h) b4 (neg2 b158) b308 b305 b307 (neg2 b70)

theorem d18694 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 58 ∨ ¬ v 5 ∨ ¬ v 59 ∨ ¬ v 199 ∨ ¬ v 230 ∨ v 82 ∨ v 34 ∨ v 189 ∨ v 81 ∨ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b229 : v 229 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b96 : v 96 := u2x1 h.g31.c3946 (neg2 b229)
  have b84 : ¬ v 84 := u3x1 h.g31.c3951 (neg2 b229) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b346 : v 346 := u5x3 (d17035 v h) (neg2 b230) b34 (neg2 b83) b345
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u3x2 h.g52.c7136 (neg2 b346) (neg2 b199)
  have b62 : v 62 := u5x2 h.g20.c2837 b58 b69 b71 (neg2 b96)
  have b11 : ¬ v 11 := u4x1 h.g2.c184 (neg2 b5) (neg2 b59) (neg2 b62)
  have b38 : ¬ v 38 := u4x1 h.g8.c688 (neg2 b35) (neg2 b59) (neg2 b62)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d18695 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 50 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 76 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  exact u7x7 (d18527 v h) (neg2 b50) (neg2 b31) b73 (neg2 b2) (neg2 b26) b74 b76

theorem d18696 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 226 ∨ ¬ v 59 ∨ ¬ v 199 ∨ ¬ v 230 ∨ v 34 ∨ v 228 ∨ ¬ v 2 ∨ v 189 ∨ v 81 ∨ v 3 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b226 : ¬ v 226 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b58 : ¬ v 58 := u4x2 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b59)
  have b94 : ¬ v 94 := u3x2 (d12738 v h) b58 b101
  have b229 : ¬ v 229 := u11x0 (d18694 v h) b58 (neg2 b5) (neg2 b59) (neg2 b199) (neg2 b230) b82 b34 b189 b81 b3
  exact u5x5 (d16901 v h) b94 b226 (neg2 b230) b228 b229

theorem d18697 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 122 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b50 : v 50 := u5x3 h.g35.c4517 b18 b34 (neg2 b158) (neg2 b230)
  have b199 : v 199 := u5x3 h.g35.c4511 b18 b34 (neg2 b158) (neg2 b230)
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b59 : v 59 := u5x4 h.g37.c4714 b6 b122 b43 (neg2 b199)
  have b4 : v 4 := u5x0 (d18693 v h) b307 (neg2 b230) b3 (neg2 b70)
  have b73 : v 73 := u7x0 (d18695 v h) (neg2 b50) (neg2 b26) (neg2 b2) b27 b76 b74
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b5 : ¬ v 5 := u12x0 (d18696 v h) b226 (neg2 b59) (neg2 b199) (neg2 b230) b34 b228 (neg2 b2) b189 b81 b3 b101
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d18698 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 59 ∨ ¬ v 44 ∨ ¬ v 204 ∨ v 308 ∨ ¬ v 127 ∨ ¬ v 235 ∨ ¬ v 58 ∨ ¬ v 42 ∨ ¬ v 26 ∨ v 27 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b204 : v 204 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b308 : ¬ v 308 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b235 : v 235 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : v 58 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b60 : ¬ v 60 := u4x3 h.g8.c737 (neg2 b42) (neg2 b44) (neg2 b58)
  have b300 : ¬ v 300 := u3x0 h.g48.c6756 (neg2 b204) b60
  have b384 : ¬ v 384 := u3x0 h.g56.c7452 (neg2 b204) b60
  have b356 : ¬ v 356 := u3x0 h.g53.c7220 (neg2 b204) b60
  have b28 : ¬ v 28 := u4x1 h.g6.c541 (neg2 b26) (neg2 b42) (neg2 b44)
  have b371 : ¬ v 371 := u3x0 h.g54.c7344 (neg2 b204) b28
  have b343 : ¬ v 343 := u3x0 h.g52.c7112 (neg2 b204) b28
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b369 : ¬ v 369 := u2x0 (d8084 v h) b25
  have b341 : ¬ v 341 := u2x0 (d8077 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : ¬ v 8 := u4x1 h.g3.c289 (neg2 b4) (neg2 b42) (neg2 b44)
  have b307 : ¬ v 307 := u3x0 h.g48.c6814 (neg2 b204) b8
  have b176 : v 176 := u5x0 (d16964 v h) b308 b305 b307 (neg2 b70)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b62 : ¬ v 62 := u4x3 h.g4.c347 (neg2 b4) (neg2 b12) (neg2 b58)
  have b30 : ¬ v 30 := u4x3 h.g2.c235 (neg2 b4) (neg2 b12) (neg2 b26)
  have b383 : ¬ v 383 := u3x0 h.g56.c7446 (neg2 b176) b62
  have b355 : ¬ v 355 := u3x0 h.g53.c7214 (neg2 b176) b62
  have b299 : ¬ v 299 := u3x0 h.g48.c6749 (neg2 b176) b62
  have b370 : ¬ v 370 := u3x0 h.g54.c7338 (neg2 b176) b30
  have b342 : ¬ v 342 := u3x0 h.g52.c7106 (neg2 b176) b30
  have b94 : v 94 := u9x1 (d9189 v h) (neg2 b127) b300 b356 b384 b299 b383 b355 b59
  have b80 : ¬ v 80 := u6x4 (d17078 v h) b27 (neg2 b235) b371 b369 b370
  have b79 : ¬ v 79 := u6x2 (d17028 v h) b27 (neg2 b235) b341 b342 b343
  exact u5x5 h.g21.c2989 b60 b77 (neg2 b94) b79 b80

theorem d18699 (v : Nat → Prop) (h : Inputs v) : v 122 ∨ ¬ v 2 ∨ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b122 : ¬ v 122 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b26 : v 26 := u11x0 (d18691 v h) (neg2 b2) b6 b27 b43 b118 b76 b3 b25 b74 b18
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b230 : ¬ v 230 := u13x0 (d18697 v h) b122 (neg2 b26) (neg2 b2) b6 b27 b189 b43 b81 b76 b3 b74 b18
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b42 : v 42 := u8x1 (d18650 v h) b230 b34 b122 (neg2 b158) b6 b43 b18
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b58 : v 58 := u5x4 h.g35.c4512 b18 b34 (neg2 b158) b199
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b308 : ¬ v 308 := u3x0 h.g48.c6821 (neg2 b235) b6
  have b204 : v 204 := u5x3 h.g37.c4818 b27 (neg2 b127) b43 (neg2 b235)
  have b44 : v 44 := u5x0 (d10432 v h) (neg2 b127) b43 (neg2 b204) (neg2 b235)
  have b5 : v 5 := u2x1 (d8048 v h) (neg2 b127)
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b4 : ¬ v 4 := u14x0 (d18698 v h) b59 (neg2 b44) (neg2 b204) b308 (neg2 b127) (neg2 b235) (neg2 b58) (neg2 b42) (neg2 b26) b27 b3 b25 (neg2 b70)
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  exact u3x3 h.g48.c6812 (neg2 b307) (neg2 b194) b4

theorem d18700 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 26 ∨ v 6 ∨ v 43 ∨ v 76 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  exact u4x4 h.g3.c292 (neg2 b4) (neg2 b14) (neg2 b42) (neg2 b47)

theorem d18701 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 4 ∨ ¬ v 26 ∨ v 6 ∨ v 27 ∨ v 43 ∨ v 76 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b29 : ¬ v 29 := u8x0 (d18700 v h) (neg2 b42) (neg2 b4) (neg2 b26) b6 b43 b76 b74
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g2.c236 (neg2 b4) (neg2 b26) (neg2 b31)
  have b47 : ¬ v 47 := u4x3 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42)
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b45 : v 45 := u5x1 h.g18.c2309 b43 b74 b47 b76
  exact u4x4 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42) (neg2 b45)

theorem d18702 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 157 ∨ ¬ v 122 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 43 ∨ v 76 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : v 122 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b235 : ¬ v 235 := u5x1 (d16947 v h) b43 (neg2 b85) b293 b292
  have b50 : ¬ v 50 := u7x1 (d18695 v h) b73 (neg2 b26) (neg2 b2) b27 b76 b74
  exact u5x5 h.g35.c4489 b18 (neg2 b122) (neg2 b158) b50 b235

theorem d18703 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b2 : v 2 := u11x0 (d18686 v h) b6 b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b26 : v 26 := u11x0 (d18691 v h) (neg2 b2) b6 b27 b43 b118 b76 b3 b25 b74 b18
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b122 : v 122 := u12x0 (d18699 v h) (neg2 b2) b6 b27 b189 b43 b81 b76 b3 b25 b74 b18
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b267 : v 267 := u4x1 (d17366 v h) b266 (neg2 b122) b18
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b42 : v 42 := u11x0 (d18702 v h) b157 (neg2 b122) (neg2 b26) (neg2 b2) b27 b43 b76 (neg2 b158) b74 b18
  have b4 : ¬ v 4 := u8x1 (d18701 v h) (neg2 b42) (neg2 b26) b6 b27 b43 b76 b74
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b50 : v 50 := u5x3 h.g35.c4489 b18 (neg2 b122) (neg2 b158) b235
  exact u7x7 (d18695 v h) b73 (neg2 b50) (neg2 b26) (neg2 b2) b27 b76 b74

theorem d18704 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b16 : v 16 := u5x4 h.g10.c1101 b3 b10 (neg2 b70) b14
  have b40 : ¬ v 40 := u4x3 h.g3.c270 (neg2 b6) (neg2 b16) (neg2 b35)
  have b15 : ¬ v 15 := u4x1 h.g0.c13 (neg2 b2) (neg2 b4) (neg2 b16)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18705 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 50 ∨ ¬ v 51 ∨ ¬ v 127 ∨ v 4 ∨ v 124 ∨ v 34 ∨ ¬ v 75 ∨ v 43 ∨ v 81 ∨ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b127 : v 127 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b126 : ¬ v 126 := u3x0 h.g24.c3288 (neg2 b88) b43
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b125 : v 125 := u5x3 (d17113 v h) b81 (neg2 b127) b124 b126
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b19 : v 19 := u3x2 h.g23.c3278 (neg2 b125) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b54 : ¬ v 54 := u4x3 h.g5.c464 (neg2 b19) (neg2 b22) (neg2 b51)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d18706 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 5 ∨ v 4 ∨ v 34 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b199 : ¬ v 199 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b58 : v 58 := u5x4 h.g35.c4512 b18 b34 (neg2 b158) b199
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b51 : v 51 := u5x3 h.g38.c4824 b27 (neg2 b127) b43 (neg2 b235)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b157 : ¬ v 157 := u12x0 (d18705 v h) b50 (neg2 b51) (neg2 b127) b4 b124 b34 (neg2 b75) b43 b81 b3 b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  exact u4x4 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58) (neg2 b63)

theorem d18707 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 337 ∨ v 71 ∨ ¬ v 38 ∨ v 72 ∨ ¬ v 73 ∨ v 230 ∨ v 122 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 ∨ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inl z))
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b194 : ¬ v 194 := u9x0 (d18665 v h) b21 (neg2 b73) (neg2 b75) b282 b338 b281 b337 b18
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b12 : v 12 := u5x0 h.g41.c5522 b122 b46 b194 b230
  have b10 : v 10 := u5x0 h.g40.c5197 b122 b45 b194 b230
  exact u4x4 h.g3.c275 (neg2 b10) (neg2 b12) (neg2 b37) (neg2 b38)

theorem d18708 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 5 ∨ v 230 ∨ v 122 ∨ v 4 ∨ v 82 ∨ v 34 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 27 ∨ v 189 ∨ v 81 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b82 : ¬ v 82 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b78 : v 78 := u6x0 (d13014 v h) b25 (neg2 b115) (neg2 b6) (neg2 b70) (neg2 b5)
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b29 : ¬ v 29 := u14x0 (d18707 v h) b337 b71 (neg2 b38) b72 (neg2 b73) b230 b122 (neg2 b75) (neg2 b26) (neg2 b2) b189 b3 b18
  have b80 : ¬ v 80 := u5x4 h.g14.c1582 b25 b29 (neg2 b78) b67
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u7x7 (d15290 v h) b80 (neg2 b8) b79 b77 b27 (neg2 b5) (neg2 b6)

theorem d18709 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 230 ∨ v 122 ∨ ¬ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u11x0 (d18704 v h) (neg2 b26) (neg2 b2) (neg2 b6) b27 b189 b43 b76 b3 (neg2 b70) b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b73 : ¬ v 73 := u18x0 (d18708 v h) (neg2 b5) b230 b122 b4 b82 b34 (neg2 b75) (neg2 b26) (neg2 b2) (neg2 b6) b27 b189 b81 b3 b25 (neg2 b70) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b50 : ¬ v 50 := u7x1 (d18695 v h) b73 (neg2 b26) (neg2 b2) b27 b76 b74
  have b42 : ¬ v 42 := u4x2 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b47)
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b59 : ¬ v 59 := u4x3 h.g2.c176 (neg2 b2) (neg2 b5) (neg2 b58)
  have b63 : ¬ v 63 := u4x3 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58)
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d18710 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 122 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b4 : ¬ v 4 := u11x0 (d18704 v h) (neg2 b26) (neg2 b2) (neg2 b6) b27 b189 b43 b76 b3 (neg2 b70) b74
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : ¬ v 5 := u15x0 (d18709 v h) b230 b122 (neg2 b26) (neg2 b2) (neg2 b6) b27 b189 b43 b81 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b42 : ¬ v 42 := u8x0 (d18547 v h) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b72 : ¬ v 72 := u6x1 (d17389 v h) b33 (neg2 b6) b3 b9 (neg2 b107)
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b115 : ¬ v 115 := u3x0 h.g23.c3211 (neg2 b71) b3
  exact u3x3 (d17105 v h) b3 b116 b115

theorem d18711 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 4 ∨ v 34 ∨ ¬ v 75 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : v 230 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b142 : ¬ v 142 := u2x0 h.g25.c3383 b82
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b50 : v 50 := u5x3 h.g35.c4517 b18 b34 (neg2 b158) (neg2 b230)
  have b199 : v 199 := u5x3 h.g35.c4511 b18 b34 (neg2 b158) (neg2 b230)
  have b73 : v 73 := u7x0 (d18695 v h) (neg2 b50) (neg2 b26) (neg2 b2) b27 b76 b74
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b229 : v 229 := u6x5 (d16903 v h) b4 (neg2 b70) b226 (neg2 b230) b228
  have b72 : ¬ v 72 := u3x1 h.g31.c3948 (neg2 b229) b4
  have b84 : ¬ v 84 := u3x1 h.g31.c3951 (neg2 b229) b34
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b143 : ¬ v 143 := u2x0 h.g25.c3391 b84
  have b83 : v 83 := u4x2 h.g15.c1761 b81 b82 b84
  have b144 : ¬ v 144 := u4x1 (d17144 v h) b81 b142 b143
  have b346 : v 346 := u5x3 (d17035 v h) (neg2 b230) b34 (neg2 b83) b345
  have b38 : v 38 := u5x2 h.g15.c1864 b34 b69 (neg2 b83) b72
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b35 : v 35 := u3x2 h.g52.c7136 (neg2 b346) (neg2 b199)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b339 : v 339 := u6x4 (d17026 v h) (neg2 b230) b18 b337 b338 (neg2 b75)
  exact u3x3 h.g51.c7078 (neg2 b339) (neg2 b199) b19

theorem d18712 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 2 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b4 : ¬ v 4 := u11x0 (d18704 v h) (neg2 b26) (neg2 b2) (neg2 b6) b27 b189 b43 b76 b3 (neg2 b70) b74
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b122 : v 122 := u13x1 (d18710 v h) b230 (neg2 b26) (neg2 b2) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b42 : v 42 := u11x0 (d18702 v h) b157 (neg2 b122) (neg2 b26) (neg2 b2) b27 b43 b76 (neg2 b158) b74 b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  exact u4x4 h.g6.c544 (neg2 b26) (neg2 b31) (neg2 b42) (neg2 b47)

theorem d18713 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 27 ∨ v 189 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b270 : ¬ v 270 := u3x0 h.g45.c6506 (neg2 b158) b26
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b5 : ¬ v 5 := u4x1 h.g0.c8 (neg2 b2) (neg2 b4) (neg2 b6)
  have b34 : ¬ v 34 := u6x2 (d17395 v h) (neg2 b4) (neg2 b2) (neg2 b6) b153 b189
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b79 : ¬ v 79 := u3x1 h.g22.c3146 (neg2 b107) b27
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b271 : ¬ v 271 := u3x0 h.g45.c6515 (neg2 b199) b27
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b272 : v 272 := u4x2 (d17376 v h) b25 b271 b270
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b235 : ¬ v 235 := u3x1 h.g46.c6523 (neg2 b272) b27
  have b230 : ¬ v 230 := u3x1 h.g46.c6522 (neg2 b272) b26
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b41 : v 41 := u4x2 (d7984 v h) b230 b3 b194
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b122 : ¬ v 122 := u5x1 (d16880 v h) b82 b121 b120 b118
  have b51 : ¬ v 51 := u4x3 h.g3.c316 (neg2 b4) (neg2 b6) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b47 : v 47 := u5x2 h.g43.c5847 b14 b122 b194 b230
  have b53 : v 53 := u5x1 h.g19.c2634 b51 b74 b55 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b9 : ¬ v 9 := u4x1 h.g1.c150 (neg2 b2) (neg2 b50) (neg2 b53)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  exact u6x6 (d17389 v h) b33 (neg2 b72) (neg2 b6) b3 b9 (neg2 b107)

theorem d18714 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 34 ∨ v 110 ∨ v 26 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b116 : ¬ v 116 := u2x0 h.g23.c3217 b84
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  exact u3x3 h.g23.c3213 (neg2 b115) (neg2 b79) b25

theorem d18715 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 122 ∨ v 157 ∨ v 4 ∨ v 26 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b79 : ¬ v 79 := u5x3 h.g14.c1683 b27 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b5 : ¬ v 5 := u6x5 (d13014 v h) b78 b25 (neg2 b115) (neg2 b6) (neg2 b70)
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b46 : ¬ v 46 := u4x2 h.g6.c558 (neg2 b30) (neg2 b31) (neg2 b47)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b11 : ¬ v 11 := u4x0 h.g1.c82 (neg2 b13) (neg2 b30) (neg2 b31)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b12 : ¬ v 12 := u8x1 (d10695 v h) b225 b11 b189 (neg2 b6) b5 b153 (neg2 b199)
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d18718 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 78 ∨ ¬ v 6 ∨ v 27 ∨ v 43 ∨ v 77 ∨ ¬ v 70 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b107 : ¬ v 107 := u3x0 h.g22.c3146 (neg2 b79) b27
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b8 : v 8 := u10x1 (d18610 v h) b77 b80 b35 (neg2 b5) b78 (neg2 b6) b43 b27 (neg2 b70)
  have b51 : v 51 := u5x3 h.g38.c4852 b27 b35 b43 b59
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b13 : ¬ v 13 := u8x2 (d12459 v h) (neg2 b51) (neg2 b8) b80 (neg2 b6) (neg2 b5) b78 b77
  exact u4x4 (d7904 v h) b80 b13 b78 b7

theorem d18719 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u11x0 (d18712 v h) (neg2 b2) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b4 : ¬ v 4 := u12x0 (d18713 v h) b26 (neg2 b2) (neg2 b6) b27 b189 b33 b76 b3 b25 b74 b18
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b107 : v 107 := u10x0 (d16167 v h) b43 b27 b110 b106 (neg2 b70) b4 b26 (neg2 b80) b118
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b122 : v 122 := u15x1 (d18715 v h) (neg2 b75) b157 b4 b26 (neg2 b2) (neg2 b6) b27 b189 b43 b76 b3 b25 b74 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  exact u6x6 (d16881 v h) b4 (neg2 b70) (neg2 b122) b121 b120 b118

theorem d18720 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ ¬ v 5 ∨ ¬ v 6 ∨ v 27 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  exact u7x7 (d15290 v h) b80 (neg2 b8) b79 b77 b27 (neg2 b5) (neg2 b6)

theorem d18721 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 42 ∨ v 35 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 43 ∨ v 76 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b45 : ¬ v 45 := u4x3 h.g6.c542 (neg2 b26) (neg2 b29) (neg2 b42)
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2309 b43 b45 b74 b76
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d18722 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 5 ∨ v 66 ∨ ¬ v 6 ∨ v 27 ∨ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u5x3 h.g15.c1737 b27 b29 b74 b76
  have b80 : v 80 := u7x1 (d18720 v h) b79 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d18723 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 26 ∨ ¬ v 34 ∨ v 66 ∨ ¬ v 6 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b35 : ¬ v 35 := u4x3 h.g3.c260 (neg2 b4) (neg2 b6) (neg2 b34)
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b29 : v 29 := u10x0 (d18722 v h) (neg2 b5) b66 (neg2 b6) b27 b76 b3 b25 (neg2 b70) b74
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1981 b35 b37 b74 b76
  have b14 : ¬ v 14 := u4x1 h.g3.c264 (neg2 b4) (neg2 b34) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b68 : v 68 := u5x4 h.g10.c1099 b3 b10 (neg2 b70) b14
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d18724 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 156 ∨ ¬ v 26 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u10x0 (d18719 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b4 : ¬ v 4 := u13x0 (d18723 v h) (neg2 b26) (neg2 b34) b66 (neg2 b6) b27 b189 b43 b76 b3 b25 (neg2 b70) b74
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b29 : v 29 := u10x0 (d18722 v h) (neg2 b5) b66 (neg2 b6) b27 b76 b3 b25 (neg2 b70) b74
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b39 : v 39 := u5x3 h.g15.c1822 b33 b37 b66 b68
  have b83 : ¬ v 83 := u5x3 h.g15.c1819 b33 b37 b66 b68
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1087 b3 b10 b66 b68
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b35 : ¬ v 35 := u4x2 h.g3.c269 (neg2 b6) (neg2 b14) (neg2 b39)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b42 : ¬ v 42 := u8x1 (d18721 v h) (neg2 b29) b35 (neg2 b26) (neg2 b34) b43 b76 b74
  exact u7x7 (d15161 v h) b72 b71 b18 b42 b69 (neg2 b41) (neg2 b17)

theorem d18725 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ ¬ v 26 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : ¬ v 156 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b2 : ¬ v 2 := u10x0 (d18719 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b4 : ¬ v 4 := u13x0 (d18723 v h) (neg2 b26) (neg2 b34) b66 (neg2 b6) b27 b189 b43 b76 b3 b25 (neg2 b70) b74
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b5 : ¬ v 5 := u12x0 (d18724 v h) b156 (neg2 b26) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  exact u7x7 (d8760 v h) b68 b66 b67 b3 (neg2 b6) b33 (neg2 b35)

theorem d18726 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b2 : ¬ v 2 := u10x0 (d18719 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b156 : v 156 := u11x0 (d18725 v h) (neg2 b26) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b75 : ¬ v 75 := u3x1 h.g25.c3477 (neg2 b156) b18
  have b67 : ¬ v 67 := u3x1 h.g25.c3475 (neg2 b156) b2
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b29 : v 29 := u5x1 h.g15.c1734 b27 b74 b75 b76
  have b5 : v 5 := u3x0 (d17352 v h) b106 b107
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b35 : v 35 := u5x0 h.g16.c1978 b37 b74 b75 b76
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b40 : v 40 := u5x4 h.g15.c1818 b33 b37 b66 b67
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b16 : ¬ v 16 := u4x1 h.g3.c270 (neg2 b6) (neg2 b35) (neg2 b40)
  exact u5x5 h.g10.c1086 b3 b10 b66 b67 b16

theorem d18727 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : v 6 := u10x0 (d18703 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b2 : ¬ v 2 := u10x0 (d18719 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b26 : ¬ v 26 := u10x0 (d18726 v h) b27 b189 b43 b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b80 : v 80 := u8x0 (d18718 v h) b78 (neg2 b6) b27 b43 b77 (neg2 b70) b106
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  exact u9x9 (d15426 v h) b18 b4 (neg2 b80) b101 b118 b111 b26 b27 b154

theorem d18728 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 153 ∨ v 25 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  exact u8x8 (d17989 v h) (neg2 b26) b25 b67 b153 (neg2 b35) b189 (neg2 b27) (neg2 b2)

theorem d18729 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ ¬ v 42 ∨ ¬ v 86 ∨ ¬ v 4 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b42 : v 42 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b44 : v 44 := u5x0 h.g18.c2339 b77 (neg2 b86) b79 b80
  exact u4x4 h.g3.c289 (neg2 b4) (neg2 b8) (neg2 b42) (neg2 b44)

theorem d18730 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 29 ∨ v 66 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b68 : v 68 := u5x4 h.g13.c1575 b25 b29 b66 (neg2 b79)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  exact u2x2 (d16350 v h) (neg2 b68) (neg2 b116)

theorem d18731 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ v 80 ∨ ¬ v 4 ∨ v 79 ∨ v 77 ∨ v 101 := by
  apply Classical.byContradiction
  intro rejected
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  exact u7x7 (d18729 v h) b79 b80 (neg2 b42) (neg2 b86) (neg2 b4) b77 (neg2 b70)

theorem d18732 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 27 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c73 (neg2 b5) (neg2 b27) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  exact u5x5 h.g42.c5802 b13 b39 b153 b189 b225

theorem d18733 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 266 ∨ v 153 ∨ v 25 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : ¬ v 2 := u8x0 (d18728 v h) (neg2 b26) (neg2 b27) b189 b43 b153 b25 b106
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b31 : ¬ v 31 := u7x0 (d18732 v h) (neg2 b34) (neg2 b5) (neg2 b26) (neg2 b27) b189 b153
  have b32 : v 32 := u5x4 h.g14.c1598 b25 b29 b30 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18734 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 5 ∨ v 110 ∨ v 26 ∨ ¬ v 27 ∨ v 189 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b35 : ¬ v 35 := u6x1 (d17710 v h) (neg2 b29) (neg2 b5) (neg2 b27) b153 b189
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d18735 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 4 ∨ v 34 ∨ ¬ v 2 ∨ v 78 ∨ v 26 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b27) (neg2 b30)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b36 : ¬ v 36 := u4x2 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b38)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b8 : ¬ v 8 := u4x3 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b4)
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b13 : ¬ v 13 := u4x1 h.g0.c12 (neg2 b2) (neg2 b4) (neg2 b14)
  have b59 : ¬ v 59 := u8x4 (d17481 v h) b69 b72 b26 (neg2 b5) (neg2 b27) b71 (neg2 b79)
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b199 : ¬ v 199 := u5x3 h.g37.c4768 b6 b35 b43 b59
  have b194 : v 194 := u5x3 h.g37.c4765 b6 b35 b43 b59
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b235 : v 235 := u5x4 h.g35.c4510 b18 b34 (neg2 b158) b199
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  exact u6x6 (d17021 v h) b19 (neg2 b235) b337 b338 b339 (neg2 b75)

theorem d18736 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 75 ∨ ¬ v 4 ∨ v 34 ∨ ¬ v 2 ∨ v 78 ∨ v 26 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b80 : v 80 := u16x0 (d18735 v h) (neg2 b5) (neg2 b75) (neg2 b4) b34 (neg2 b2) b78 b26 b6 (neg2 b27) b189 b43 b3 b25 (neg2 b70) b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d18737 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 34 ∨ ¬ v 2 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b157 : ¬ v 157 := u6x0 (d18714 v h) b34 b110 b26 b3 b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u8x0 (d18480 v h) (neg2 b4) b43 (neg2 b2) b26 b6 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b5 : ¬ v 5 := u15x0 (d18736 v h) (neg2 b75) (neg2 b4) b34 (neg2 b2) b78 b26 b6 (neg2 b27) b189 b43 b3 b25 (neg2 b70) b18
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b73 : v 73 := u5x1 h.g10.c1126 b6 (neg2 b70) b14 b76
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b86 : v 86 := u5x0 (d16887 v h) b157 b156 (neg2 b158) b154
  have b42 : v 42 := u3x0 (d12721 v h) b101 (neg2 b86)
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b45 : ¬ v 45 := u4x3 h.g3.c290 (neg2 b4) (neg2 b10) (neg2 b42)
  exact u5x5 h.g18.c2309 b43 b45 b74 b47 b76

theorem d18738 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 154 ∨ ¬ v 5 ∨ v 34 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b35 : ¬ v 35 := u8x0 (d17711 v h) (neg2 b5) (neg2 b27) b68 b153 b25 b189 (neg2 b79)
  have b59 : ¬ v 59 := u8x4 (d17481 v h) b69 b72 b26 (neg2 b5) (neg2 b27) b71 (neg2 b79)
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  have b199 : ¬ v 199 := u5x3 h.g37.c4768 b6 b35 b43 b59
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b46 : ¬ v 46 := u4x2 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b47)
  have b58 : v 58 := u5x4 h.g35.c4512 b18 b34 (neg2 b158) b199
  have b42 : ¬ v 42 := u4x0 h.g8.c740 (neg2 b47) (neg2 b58) (neg2 b63)
  exact u5x5 h.g17.c2213 b42 (neg2 b85) b46 b71 b72

theorem d18739 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 5 ∨ v 34 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b79 : ¬ v 79 := u13x0 (d18738 v h) (neg2 b154) (neg2 b5) b34 b6 (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b30 : v 30 := u5x2 h.g14.c1672 b26 b29 b71 (neg2 b80)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  exact u4x4 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35) (neg2 b38)

theorem d18740 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 110 ∨ v 26 ∨ v 43 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b156 : v 156 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b79 : ¬ v 79 := u3x1 h.g25.c3478 (neg2 b156) b26
  have b107 : ¬ v 107 := u3x0 h.g22.c3148 (neg2 b87) b43
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : ¬ v 112 := u2x0 (d7536 v h) b107
  exact u4x4 (d17368 v h) b77 b110 b111 b112

theorem d18741 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ ¬ v 2 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 118 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : ¬ v 34 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b157 : ¬ v 157 := u6x0 (d18714 v h) b34 b110 b26 b3 b25
  have b4 : ¬ v 4 := u12x0 (d18737 v h) b34 (neg2 b2) b6 (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b5 : ¬ v 5 := u12x1 (d18739 v h) (neg2 b154) b34 b6 (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b75 : v 75 := u5x3 h.g18.c2276 b43 (neg2 b85) b74 b76
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b87 : ¬ v 87 := u5x3 h.g18.c2279 b43 (neg2 b85) b74 b76
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b170 : ¬ v 170 := u2x0 h.g26.c3565 b87
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b190 : ¬ v 190 := u3x0 h.g28.c3696 (neg2 b85) b42
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b88 : ¬ v 88 := u12x1 (d18639 v h) b42 b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b293 : ¬ v 293 := u3x0 h.g47.c6697 (neg2 b199) b43
  have b275 : ¬ v 275 := u3x0 h.g46.c6548 (neg2 b199) b5
  have b171 : ¬ v 171 := u2x0 h.g27.c3573 b88
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b172 : ¬ v 172 := u4x2 (d17184 v h) b86 b171 b170
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b122 : v 122 := u5x1 h.g37.c4712 b6 b43 (neg2 b199) b230
  have b274 : ¬ v 274 := u2x0 h.g46.c6537 b172
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b292 : ¬ v 292 := u3x0 h.g47.c6688 (neg2 b122) b42
  have b46 : ¬ v 46 := u4x2 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b47)
  exact u5x5 (d16948 v h) (neg2 b248) b46 (neg2 b85) b293 b292

theorem d18742 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 6 ∨ v 189 ∨ v 76 ∨ v 153 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b14 : ¬ v 14 := u6x0 (d16665 v h) (neg2 b2) (neg2 b4) b153 b189 (neg2 b34)
  have b10 : v 10 := u5x1 h.g11.c1171 b6 b74 b14 b76
  have b9 : ¬ v 9 := u4x1 h.g0.c10 (neg2 b2) (neg2 b4) (neg2 b10)
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  exact u5x5 h.g39.c5152 b9 b37 b153 b189 b225

theorem d18743 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 39 ∨ ¬ v 38 ∨ v 72 ∨ v 35 ∨ ¬ v 34 ∨ v 6 ∨ v 43 ∨ v 76 ∨ v 69 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b154 : v 154 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b42 : ¬ v 42 := u7x1 (d18606 v h) b73 b35 (neg2 b34) b43 b74 b76
  have b46 : ¬ v 46 := u4x2 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b47)
  exact u5x5 h.g17.c2186 b42 b69 b46 b71 b72

theorem d18744 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 38 ∨ ¬ v 30 ∨ v 80 ∨ v 72 ∨ v 35 ∨ v 4 ∨ ¬ v 34 ∨ v 156 ∨ v 78 ∨ v 6 ∨ ¬ v 27 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b27) (neg2 b30)
  have b36 : ¬ v 36 := u4x2 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b38)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b154 : ¬ v 154 := u12x0 (d18743 v h) (neg2 b39) (neg2 b38) b72 b35 (neg2 b34) b6 b43 b76 b69 b74 b18
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b73 : ¬ v 73 := u12x6 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 b124 b196 b19 b81 b18
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b47 : v 47 := u5x3 h.g18.c2255 b43 b73 b74 b76
  have b87 : ¬ v 87 := u5x3 h.g18.c2252 b43 b73 b74 b76
  have b42 : ¬ v 42 := u7x1 (d18606 v h) b73 b35 (neg2 b34) b43 b74 b76
  have b46 : ¬ v 46 := u4x2 h.g7.c642 (neg2 b38) (neg2 b39) (neg2 b47)
  have b85 : v 85 := u6x1 (d16828 v h) b42 b69 b87 b46 b71
  exact u5x5 h.g17.c2214 b42 (neg2 b85) b46 b71 (neg2 b88)

theorem d18745 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b34 : v 34 := u12x0 (d18741 v h) (neg2 b2) b6 (neg2 b27) b189 b43 b118 b76 b3 b25 b74 b18
  have b4 : ¬ v 4 := u8x0 (d18742 v h) (neg2 b34) (neg2 b2) b6 b189 b76 b153 b74
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b115 : ¬ v 115 := u4x0 (d12617 v h) b110 b35 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b228 : ¬ v 228 := u3x0 h.g31.c3942 (neg2 b79) b26
  have b120 : ¬ v 120 := u3x0 h.g23.c3246 (neg2 b79) b26
  have b192 : ¬ v 192 := u3x0 h.g28.c3710 (neg2 b79) b26
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b75 : ¬ v 75 := u19x0 (d18744 v h) (neg2 b38) (neg2 b30) b80 b72 b35 b4 (neg2 b34) b156 b78 b6 (neg2 b27) b43 b81 b76 b3 b77 b74 b18
  have b73 : v 73 := u5x1 h.g10.c1120 b6 (neg2 b70) b75 b76
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b88 : ¬ v 88 := u12x1 (d18639 v h) b42 b228 b192 b120 b4 b190 b226 b6 b43 (neg2 b70) b118
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  exact u2x2 h.g25.c3482 (neg2 b157) b88

theorem d18746 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b34 : v 34 := u12x0 (d18741 v h) (neg2 b2) b6 (neg2 b27) b189 b43 b118 b76 b3 b25 b74 b18
  have b4 : ¬ v 4 := u8x0 (d18742 v h) (neg2 b34) (neg2 b2) b6 b189 b76 b153 b74
  have b5 : ¬ v 5 := u12x0 (d18745 v h) (neg2 b2) b6 (neg2 b27) b189 b43 b81 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b307 : ¬ v 307 := u3x0 h.g48.c6813 (neg2 b199) b6
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b122 : v 122 := u5x1 h.g37.c4712 b6 b43 (neg2 b199) b230
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b121 : v 121 := u6x3 (d16881 v h) b4 (neg2 b70) (neg2 b122) b120 b118
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b80 : ¬ v 80 := u3x1 h.g23.c3254 (neg2 b121) b26
  have b52 : v 52 := u5x0 h.g20.c2661 b77 b78 b55 b80
  have b36 : v 36 := u5x0 h.g16.c2012 b77 b78 b39 (neg2 b84)
  exact u4x4 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50) (neg2 b52)

theorem d18747 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u9x0 (d18733 v h) b6 (neg2 b27) b189 b43 b266 b153 b25 b106
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b2 : ¬ v 2 := u11x0 (d18746 v h) b6 (neg2 b27) b189 b43 b81 b76 b3 b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b79 : ¬ v 79 := u5x0 (d18730 v h) b29 b66 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d18748 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 38 ∨ v 80 ∨ v 72 ∨ ¬ v 5 ∨ ¬ v 34 ∨ v 78 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 189 ∨ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b36 : ¬ v 36 := u4x2 h.g5.c412 (neg2 b20) (neg2 b22) (neg2 b38)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b8 : ¬ v 8 := u4x3 h.g0.c14 (neg2 b5) (neg2 b7) (neg2 b6)
  have b71 : ¬ v 71 := u5x3 h.g11.c1204 b8 b77 (neg2 b70) b80
  have b52 : ¬ v 52 := u8x0 (d12643 v h) b72 (neg2 b22) b69 b71 (neg2 b7) (neg2 b20) (neg2 b2)
  have b55 : v 55 := u5x3 h.g20.c2661 b52 b77 b78 b80
  have b54 : ¬ v 54 := u4x2 h.g8.c670 (neg2 b38) (neg2 b39) (neg2 b55)
  have b50 : ¬ v 50 := u4x2 h.g7.c656 (neg2 b34) (neg2 b39) (neg2 b55)
  exact u5x5 h.g19.c2511 b50 b69 b54 b71 b72

theorem d18749 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u8x1 (d18728 v h) (neg2 b2) (neg2 b27) b189 b43 b153 b25 b106
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b11 : ¬ v 11 := u4x1 h.g0.c72 (neg2 b5) (neg2 b27) (neg2 b30)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b75 : ¬ v 75 := u14x0 (d18748 v h) (neg2 b38) b80 b72 (neg2 b5) (neg2 b34) b78 (neg2 b2) (neg2 b6) b189 b3 b77 (neg2 b70) b18
  have b45 : v 45 := u5x1 h.g18.c2303 b43 b74 b75 b76
  have b37 : v 37 := u5x1 h.g16.c1978 b35 b74 b75 b76
  have b61 : v 61 := u5x1 h.g21.c2953 b59 b74 b75 b76
  have b42 : ¬ v 42 := u4x2 h.g7.c626 (neg2 b34) (neg2 b37) (neg2 b45)
  have b46 : ¬ v 46 := u4x3 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b45)
  have b58 : ¬ v 58 := u4x2 h.g8.c682 (neg2 b34) (neg2 b37) (neg2 b61)
  have b62 : ¬ v 62 := u4x3 h.g8.c695 (neg2 b37) (neg2 b38) (neg2 b61)
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  have b63 : v 63 := u5x3 h.g20.c2842 b58 b69 b62 b72
  exact u4x4 h.g8.c752 (neg2 b45) (neg2 b47) (neg2 b61) (neg2 b63)

theorem d18750 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 13 ∨ v 127 ∨ ¬ v 34 ∨ v 78 ∨ ¬ v 2 ∨ ¬ v 158 ∨ v 77 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b58 : ¬ v 58 := u7x6 (d12388 v h) (neg2 b2) (neg2 b13) (neg2 b34) b80 b77 b78
  have b36 : v 36 := u5x0 h.g16.c2011 b77 b78 b39 b80
  have b50 : v 50 := u5x3 h.g35.c4464 b18 b127 (neg2 b158) b58
  have b52 : ¬ v 52 := u4x3 h.g7.c653 (neg2 b34) (neg2 b36) (neg2 b50)
  have b55 : ¬ v 55 := u4x3 h.g1.c152 (neg2 b2) (neg2 b13) (neg2 b50)
  exact u5x5 h.g20.c2661 b52 b77 b78 b55 b80

theorem d18751 (v : Nat → Prop) (h : Inputs v) : v 73 ∨ ¬ v 34 ∨ v 189 ∨ v 153 ∨ v 74 ∨ v 76 ∨ ¬ v 2 ∨ v 18 ∨ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b73 : ¬ v 73 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b63 : ¬ v 63 := u10x2 (d17436 v h) (neg2 b2) b5 (neg2 b34) b74 b76 b153 b189 b73 b18
  have b59 : ¬ v 59 := u10x2 (d17416 v h) b5 (neg2 b2) (neg2 b34) b74 b76 b153 b189 b73 b18
  exact u5x5 h.g21.c2905 b59 b73 b74 b63 b76

theorem d18752 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u8x1 (d18728 v h) (neg2 b2) (neg2 b27) b189 b43 b153 b25 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u6x0 (d17395 v h) (neg2 b2) (neg2 b34) (neg2 b6) b153 b189
  have b5 : ¬ v 5 := u12x0 (d18749 v h) (neg2 b34) (neg2 b2) (neg2 b6) (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b80 : v 80 := u9x0 (d18750 v h) (neg2 b13) b127 (neg2 b34) b78 (neg2 b2) (neg2 b158) b77 b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  exact u9x9 (d18751 v h) b73 (neg2 b34) b189 b153 b74 b76 (neg2 b2) b18 b5

theorem d18753 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b26 : ¬ v 26 := u8x1 (d18728 v h) (neg2 b2) (neg2 b27) b189 b43 b153 b25 b106
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b34 : ¬ v 34 := u11x0 (d18752 v h) (neg2 b2) (neg2 b6) (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b157 : ¬ v 157 := u6x0 (d18714 v h) b34 b110 b26 b3 b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b75 : v 75 := u5x3 h.g18.c2276 b43 (neg2 b85) b74 b76
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b107 : v 107 := u4x1 (d17358 v h) b106 (neg2 b85) b43
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b95 : ¬ v 95 := u3x1 h.g22.c3150 (neg2 b107) b59
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b233 : ¬ v 233 := u2x0 h.g31.c3971 b95
  have b57 : ¬ v 57 := u4x2 h.g8.c734 (neg2 b41) (neg2 b47) (neg2 b63)
  have b30 : v 30 := u5x2 h.g14.c1593 b25 b29 (neg2 b79) b68
  have b235 : ¬ v 235 := u5x2 (d17277 v h) (neg2 b85) b43 b233 b234
  have b93 : ¬ v 93 := u2x0 (d7931 v h) b57
  have b96 : ¬ v 96 := u3x1 h.g23.c3224 (neg2 b116) b57
  have b19 : ¬ v 19 := u4x0 h.g4.c380 (neg2 b22) (neg2 b27) (neg2 b30)
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b94 : v 94 := u4x1 h.g20.c2736 b93 b95 b96
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b196 : ¬ v 196 := u3x0 h.g28.c3738 (neg2 b94) b59
  exact u6x6 (d17231 v h) (neg2 b85) b43 b196 (neg2 b199) b198 b197

theorem d18754 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 35 ∨ v 67 ∨ v 26 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b67 : ¬ v 67 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b37 : ¬ v 37 := u4x3 h.g3.c267 (neg2 b6) (neg2 b10) (neg2 b35)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  exact u5x5 h.g15.c1834 b33 b37 b38 b67 b68

theorem d18755 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 11 ∨ v 12 ∨ v 229 ∨ v 121 ∨ v 228 ∨ v 120 ∨ v 194 ∨ ¬ v 13 ∨ v 157 ∨ v 156 ∨ ¬ v 2 ∨ v 43 ∨ v 118 ∨ v 76 ∨ ¬ v 158 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b229 : ¬ v 229 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b121 : ¬ v 121 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b120 : ¬ v 120 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b154 : v 154 := u6x5 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b47 : v 47 := u5x3 h.g18.c2282 b43 (neg2 b85) b74 b76
  have b42 : ¬ v 42 := u4x2 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b47)
  have b226 : ¬ v 226 := u3x0 h.g31.c3928 (neg2 b85) b42
  have b122 : ¬ v 122 := u6x2 (d16881 v h) b4 (neg2 b70) b121 b120 b118
  have b230 : ¬ v 230 := u6x3 (d16903 v h) b4 (neg2 b70) b226 b228 b229
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d18756 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b27 : v 27 := u9x0 (d18727 v h) b189 b43 b33 b76 b3 b25 b74 b18
  have b6 : v 6 := u10x0 (d18747 v h) (neg2 b27) b189 b43 b81 b76 b3 b25 b74 b18
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b26 : ¬ v 26 := u8x1 (d18728 v h) (neg2 b2) (neg2 b27) b189 b43 b153 b25 b106
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b34 : ¬ v 34 := u11x0 (d18752 v h) (neg2 b2) (neg2 b6) (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b157 : ¬ v 157 := u6x0 (d18714 v h) b34 b110 b26 b3 b25
  have b5 : ¬ v 5 := u11x0 (d18753 v h) (neg2 b2) (neg2 b6) (neg2 b27) b189 b43 b76 b3 b25 b74 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b79 : ¬ v 79 := u10x0 (d18754 v h) (neg2 b35) b67 b26 (neg2 b6) (neg2 b27) b33 b3 b25 (neg2 b70)
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b121 : ¬ v 121 := u3x0 h.g23.c3254 (neg2 b80) b26
  have b229 : ¬ v 229 := u3x0 h.g31.c3950 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b30 : v 30 := u5x2 h.g14.c1618 b26 b69 b71 (neg2 b80)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b27) (neg2 b30)
  have b38 : ¬ v 38 := u4x3 h.g6.c520 (neg2 b27) (neg2 b30) (neg2 b35)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b4 : v 4 := u18x0 (d18755 v h) (neg2 b11) b12 b229 b121 b228 b120 b194 (neg2 b13) b157 b156 (neg2 b2) b43 b118 b76 (neg2 b158) (neg2 b70) b74
  have b72 : v 72 := u5x4 h.g15.c1864 b34 b69 b38 (neg2 b83)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b9 : v 9 := u6x4 (d17389 v h) b33 (neg2 b72) (neg2 b6) b3 (neg2 b107)
  exact u4x4 h.g0.c10 (neg2 b2) (neg2 b9) (neg2 b4) (neg2 b10)

theorem d18757 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 78 ∨ v 26 ∨ v 66 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : ¬ v 26 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b29 : ¬ v 29 := u8x0 (d18734 v h) (neg2 b5) b110 b26 (neg2 b27) b189 b3 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  exact u6x6 (d7588 v h) b25 b29 b80 b68 b78 b66

theorem d18758 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 2 ∨ ¬ v 6 ∨ ¬ v 27 ∨ v 189 ∨ v 43 ∨ v 33 ∨ v 3 ∨ v 25 ∨ v 101 ∨ v 106 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : ¬ v 26 := fun z => rejected (Or.inl z)
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b101 : ¬ v 101 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b156 : ¬ v 156 := u5x0 (d18740 v h) b110 b26 b43 b77
  have b5 : ¬ v 5 := u10x0 (d18757 v h) b78 b26 b66 (neg2 b6) (neg2 b27) b189 b3 b25 (neg2 b70)
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4682 b5 b43 b189 b225
  have b4 : ¬ v 4 := u4x0 h.g3.c260 (neg2 b6) (neg2 b34) (neg2 b35)
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d18759 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : ¬ v 189 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b27 : v 27 := u9x0 (d18727 v h) b189 b43 b33 b76 b3 b25 b74 b18
  have b6 : v 6 := u10x0 (d18747 v h) (neg2 b27) b189 b43 b81 b76 b3 b25 b74 b18
  have b2 : ¬ v 2 := u9x0 (d18756 v h) b189 b43 b33 b76 b3 b25 b74 b18
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b26 : v 26 := u11x0 (d18758 v h) b2 (neg2 b6) (neg2 b27) b189 b43 b33 b3 b25 b101 b106
  have b35 : ¬ v 35 := u4x3 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b34)
  have b29 : ¬ v 29 := u6x5 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b27)
  have b5 : v 5 := u5x0 h.g36.c4682 b35 b43 b189 b225
  have b30 : ¬ v 30 := u8x0 (d9990 v h) b225 (neg2 b26) b153 b189 (neg2 b27) (neg2 b5) (neg2 b34)
  have b31 : ¬ v 31 := u7x0 (d18732 v h) (neg2 b34) (neg2 b5) (neg2 b26) (neg2 b27) b189 b153
  have b32 : v 32 := u5x4 h.g14.c1598 b25 b29 b30 b31
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18764 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 189 ∨ v 33 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b188 : ¬ v 188 := u3x0 h.g28.c3685 (neg2 b80) b25
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b187 : v 187 := u4x2 (d17217 v h) b3 b188 (neg2 b189)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : ¬ v 83 := u3x1 h.g28.c3678 (neg2 b187) b33
  exact u2x2 h.g23.c3209 (neg2 b115) b83

theorem d18765 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 189 ∨ v 33 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b187 : ¬ v 187 := u3x0 h.g28.c3677 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b188 : v 188 := u4x1 (d17217 v h) b3 b187 (neg2 b189)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  exact u3x3 h.g28.c3686 (neg2 b188) (neg2 b84) b33

theorem d18766 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 43 ∨ v 33 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b122 : v 122 := u5x1 h.g37.c4712 b6 b43 (neg2 b199) b230
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  have b12 : ¬ v 12 := u5x3 (d14563 v h) (neg2 b38) (neg2 b35) b5 b3
  have b91 : v 91 := u2x1 h.g28.c3673 (neg2 b187)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b51 : v 51 := u3x2 h.g22.c3149 (neg2 b107) (neg2 b91)
  have b308 : v 308 := u5x1 (d16964 v h) b176 b305 b307 (neg2 b70)
  have b50 : ¬ v 50 := u4x2 h.g6.c568 (neg2 b26) (neg2 b27) (neg2 b51)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  exact u5x5 h.g35.c4489 b18 (neg2 b122) (neg2 b158) b50 b235

theorem d18767 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 27 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 43 ∨ v 118 ∨ v 76 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b228 : ¬ v 228 := u3x0 h.g31.c3941 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b226 : ¬ v 226 := u3x0 h.g31.c3925 (neg2 b73) b18
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b42 : ¬ v 42 := u8x0 (d18547 v h) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b4 : v 4 := u12x5 (d18639 v h) b42 (neg2 b88) b228 b192 b120 b190 b226 b6 b43 (neg2 b70) b118
  have b14 : ¬ v 14 := u4x3 h.g0.c12 (neg2 b2) (neg2 b13) (neg2 b4)
  have b10 : ¬ v 10 := u4x1 h.g2.c234 (neg2 b4) (neg2 b26) (neg2 b29)
  exact u5x5 h.g11.c1171 b6 b10 b74 b14 b76

theorem d18768 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 34 ∨ v 13 ∨ ¬ v 2 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c9 (neg2 b2) (neg2 b4) (neg2 b8)
  have b36 : ¬ v 36 := u4x3 h.g3.c261 (neg2 b4) (neg2 b8) (neg2 b34)
  have b11 : v 11 := u4x3 (d7922 v h) b80 b13 b7
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  exact u4x4 h.g1.c95 (neg2 b2) (neg2 b11) (neg2 b34) (neg2 b38)

theorem d18769 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ v 13 ∨ ¬ v 75 ∨ v 6 ∨ ¬ v 2 ∨ v 79 ∨ v 80 ∨ ¬ v 189 ∨ v 43 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b337 : ¬ v 337 := u2x0 h.g51.c7059 b144
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b4 : ¬ v 4 := u8x0 (d18768 v h) (neg2 b34) b13 (neg2 b2) (neg2 b8) b79 b80 b77
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b230 : ¬ v 230 := u5x2 (d18693 v h) b4 b307 b3 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b199 : ¬ v 199 := u5x3 h.g37.c4766 b6 b35 b43 b230
  have b194 : v 194 := u5x3 h.g37.c4763 b6 b35 b43 b230
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b252 : v 252 := u5x0 (d17020 v h) b337 b338 b339 (neg2 b75)
  have b22 : v 22 := u6x1 (d17022 v h) (neg2 b248) b337 b338 b339 (neg2 b75)
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b274 : v 274 := u4x0 (d16912 v h) b275 (neg2 b252) b13
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : v 7 := u3x2 h.g46.c6541 (neg2 b274) (neg2 b168)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  exact u7x7 (d15893 v h) b235 (neg2 b7) (neg2 b2) b163 b199 b20 b18

theorem d18770 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 230 ∨ v 34 ∨ v 27 ∨ v 6 ∨ ¬ v 2 ∨ ¬ v 26 ∨ v 43 ∨ v 118 ∨ v 76 ∨ ¬ v 158 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b42 : ¬ v 42 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b118 : ¬ v 118 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b158 : v 158 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b122 : v 122 := u8x3 (d18650 v h) b230 b42 b34 (neg2 b158) b6 b43 b18
  have b157 : v 157 := u11x1 (d18702 v h) b42 (neg2 b122) (neg2 b26) (neg2 b2) b27 b43 b76 (neg2 b158) b74 b18
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b84 : ¬ v 84 := u3x1 h.g26.c3487 (neg2 b157) b34
  exact u2x2 h.g23.c3250 (neg2 b121) b84

theorem d18771 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b189 : v 189 := u8x0 (d18759 v h) b43 b33 b76 b3 b25 b74 b18
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b118 : ¬ v 118 := u2x0 h.g23.c3226 b81
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u10x0 (d18766 v h) b6 (neg2 b2) (neg2 b189) b43 b33 b3 b25 b106 b18
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b120 : ¬ v 120 := u3x0 h.g23.c3245 (neg2 b75) b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b13 : ¬ v 13 := u11x0 (d18767 v h) b27 b6 (neg2 b2) (neg2 b26) b43 b118 b76 (neg2 b158) b74 b18
  have b5 : v 5 := u4x3 (d7877 v h) b76 b74 b13
  have b34 : ¬ v 34 := u14x0 (d18769 v h) (neg2 b5) b13 (neg2 b75) b6 (neg2 b2) b79 b80 (neg2 b189) b43 b3 b25 (neg2 b70) b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b42 : v 42 := u13x0 (d18770 v h) b230 b34 b27 b6 (neg2 b2) (neg2 b26) b43 b118 b76 (neg2 b158) b74 b18
  have b4 : ¬ v 4 := u8x1 (d18701 v h) (neg2 b42) (neg2 b26) b6 b27 b43 b76 b74
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b199 : v 199 := u13x0 (d18706 v h) (neg2 b5) b4 b34 (neg2 b26) (neg2 b2) b27 b43 b81 b76 b3 b74 b18
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b122 : v 122 := u5x1 h.g37.c4712 b6 b43 (neg2 b199) b230
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b121 : v 121 := u5x2 (d16880 v h) b82 (neg2 b122) b120 b118
  have b73 : v 73 := u7x0 (d18695 v h) (neg2 b50) (neg2 b26) (neg2 b2) b27 b76 b74
  have b84 : v 84 := u2x1 h.g23.c3250 (neg2 b121)
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  exact u6x6 (d16889 v h) b4 (neg2 b70) b157 b156 (neg2 b158) b154

theorem d18772 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 6 ∨ ¬ v 2 ∨ v 79 ∨ v 80 ∨ ¬ v 189 ∨ v 43 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b363 : ¬ v 363 := u3x0 h.g54.c7275 (neg2 b189) b3
  have b335 : ¬ v 335 := u3x0 h.g51.c7043 (neg2 b189) b3
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b333 : ¬ v 333 := u2x0 (d8075 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b5 : ¬ v 5 := u4x1 h.g0.c64 (neg2 b2) (neg2 b26) (neg2 b27)
  have b13 : v 13 := u9x0 (d16705 v h) (neg2 b2) (neg2 b8) b101 (neg2 b27) b74 b80 (neg2 b6) b76
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b194 : ¬ v 194 := u3x1 h.g45.c6481 (neg2 b267) b18
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b12 : ¬ v 12 := u4x1 h.g3.c268 (neg2 b6) (neg2 b35) (neg2 b38)
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b336 : ¬ v 336 := u3x0 h.g51.c7056 (neg2 b248) b12
  have b364 : ¬ v 364 := u3x0 h.g54.c7288 (neg2 b248) b12
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b71 : ¬ v 71 := u6x2 (d17016 v h) b4 (neg2 b158) b335 b336 b333
  have b72 : ¬ v 72 := u6x2 (d17066 v h) b4 (neg2 b158) b364 b363 b361
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b42 : v 42 := u7x3 (d15161 v h) b72 b71 b18 b69 (neg2 b41) (neg2 b17)
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b29 : ¬ v 29 := u8x1 (d18547 v h) (neg2 b42) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  have b47 : ¬ v 47 := u4x3 h.g1.c124 (neg2 b2) (neg2 b13) (neg2 b42)
  have b122 : v 122 := u5x1 h.g41.c5523 b12 b46 b194 (neg2 b248)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b244 : ¬ v 244 := u6x0 (d16983 v h) b29 b315 (neg2 b78) b314 b313
  have b73 : v 73 := u5x1 h.g18.c2255 b43 b74 b47 b76
  have b281 : ¬ v 281 := u3x0 h.g46.c6597 (neg2 b122) b18
  exact u5x5 (d16922 v h) b244 (neg2 b73) b282 b283 b281

theorem d18773 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b189 : v 189 := u8x0 (d18759 v h) b43 b33 b76 b3 b25 b74 b18
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b6 : v 6 := u9x0 (d18771 v h) (neg2 b2) b43 b33 b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u12x0 (d18772 v h) (neg2 b6) (neg2 b2) b79 b80 (neg2 b189) b43 b76 b3 b25 b74 b18
  have b75 : v 75 := u8x0 (d18544 v h) (neg2 b2) (neg2 b26) b43 b27 b74 b76 b18
  have b5 : ¬ v 5 := u7x2 (d18720 v h) b79 b80 (neg2 b6) b27 b77 (neg2 b70)
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b42 : ¬ v 42 := u8x0 (d18547 v h) (neg2 b29) (neg2 b13) (neg2 b2) (neg2 b26) b43 b74 b76
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  have b72 : ¬ v 72 := u6x1 (d17389 v h) b33 (neg2 b6) b3 b9 (neg2 b107)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b19 : ¬ v 19 := u4x0 h.g4.c408 (neg2 b22) (neg2 b35) (neg2 b38)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b125 : ¬ v 125 := u3x0 h.g23.c3278 (neg2 b75) b19
  have b197 : ¬ v 197 := u3x0 h.g28.c3742 (neg2 b75) b19
  have b233 : ¬ v 233 := u3x0 h.g31.c3974 (neg2 b75) b19
  exact u12x12 (d18484 v h) (neg2 b88) (neg2 b158) b233 b197 b125 b43 (neg2 b73) b124 b196 b19 b81 b18

theorem d18774 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 51 ∨ ¬ v 5 ∨ ¬ v 244 ∨ ¬ v 26 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b53 : ¬ v 53 := u4x3 h.g6.c575 (neg2 b27) (neg2 b29) (neg2 b51)
  exact u5x5 h.g40.c5159 b9 b37 b153 b53 (neg2 b244)

theorem d18775 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 270 ∨ ¬ v 8 ∨ v 261 := by
  apply Classical.byContradiction
  intro rejected
  have b314 : v 314 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b270 : v 270 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b168 : v 168 := u2x1 h.g45.c6504 (neg2 b270)
  have b176 : v 176 := u2x1 h.g49.c6868 (neg2 b314)
  have b28 : v 28 := u3x2 h.g49.c6872 (neg2 b314) (neg2 b168)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b30 : v 30 := u3x2 h.g45.c6509 (neg2 b270) (neg2 b176)
  exact u4x4 h.g3.c244 (neg2 b8) (neg2 b12) (neg2 b28) (neg2 b30)

theorem d18776 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b43 : ¬ v 43 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : v 189 := u8x0 (d18759 v h) b43 b33 b76 b3 b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b2 : ¬ v 2 := u8x0 (d18773 v h) b43 b33 b76 b3 b25 b74 b18
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b124 : ¬ v 124 := u3x0 h.g23.c3269 (neg2 b70) b6
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b5 : v 5 := u5x0 (d18515 v h) b43 b266 b2 b6
  have b199 : ¬ v 199 := u5x3 h.g37.c4712 b6 b122 b43 b230
  have b194 : v 194 := u5x3 h.g36.c4709 b6 b122 b43 b230
  have b51 : v 51 := u5x3 h.g37.c4715 b6 b122 b43 b230
  have b267 : ¬ v 267 := u2x0 h.g45.c6479 b199
  have b34 : v 34 := u5x1 h.g34.c4423 b2 b153 (neg2 b194) b225
  have b272 : ¬ v 272 := u2x0 (d7544 v h) b267
  have b127 : v 127 := u3x0 (d17361 v h) b266 b267
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b314 : ¬ v 314 := u4x0 (d18775 v h) (neg2 b270) (neg2 b8) b261
  have b29 : v 29 := u6x1 (d16983 v h) (neg2 b244) b315 (neg2 b78) b314 b313
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b27 : ¬ v 27 := u8x1 (d18774 v h) (neg2 b29) (neg2 b34) (neg2 b51) (neg2 b5) (neg2 b244) (neg2 b26) b153
  have b21 : v 21 := u5x0 h.g40.c5315 b37 b163 b199 (neg2 b244)
  have b45 : ¬ v 45 := u4x3 h.g5.c424 (neg2 b17) (neg2 b21) (neg2 b41)
  have b75 : v 75 := u5x3 h.g18.c2303 b43 b45 b74 b76
  have b4 : v 4 := u12x0 (d18683 v h) (neg2 b127) (neg2 b194) (neg2 b75) (neg2 b5) b2 b124 b43 b81 b3 (neg2 b70) b18
  have b10 : v 10 := u11x0 (d18685 v h) (neg2 b4) (neg2 b26) (neg2 b34) b2 b6 b27 b33 b76 b3 b74
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d18777 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 244 ∨ ¬ v 78 ∨ ¬ v 8 ∨ v 315 ∨ v 271 ∨ v 261 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b272 : ¬ v 272 := u3x0 h.g46.c6524 (neg2 b244) b29
  have b314 : v 314 := u6x4 (d16983 v h) (neg2 b244) b29 b315 (neg2 b78) b313
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  exact u4x4 (d18775 v h) (neg2 b314) (neg2 b270) (neg2 b8) b261

theorem d18778 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 244 ∨ ¬ v 26 ∨ v 307 ∨ v 3 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b4 : ¬ v 4 := u4x0 h.g2.c232 (neg2 b6) (neg2 b26) (neg2 b27)
  have b10 : ¬ v 10 := u4x1 h.g2.c239 (neg2 b6) (neg2 b27) (neg2 b29)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  exact u3x3 h.g48.c6823 (neg2 b308) (neg2 b244) b10

theorem d18779 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b43 : ¬ v 43 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b189 : v 189 := u8x0 (d18759 v h) b43 b33 b76 b3 b25 b74 b18
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b2 : ¬ v 2 := u8x0 (d18773 v h) b43 b33 b76 b3 b25 b74 b18
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b6 : v 6 := u8x0 (d18776 v h) b43 b33 b76 b3 b25 b74 b18
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b27 : ¬ v 27 := u8x0 (d18778 v h) (neg2 b29) (neg2 b6) (neg2 b244) (neg2 b26) b307 b3 (neg2 b70)
  have b5 : ¬ v 5 := u7x2 (d18720 v h) b79 b80 (neg2 b6) b27 b77 (neg2 b70)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b68 : v 68 := u7x0 (d8760 v h) b66 b67 b3 (neg2 b6) b33 (neg2 b35)
  have b116 : ¬ v 116 := u2x1 (d16350 v h) (neg2 b68)
  have b198 : ¬ v 198 := u3x0 h.g29.c3748 (neg2 b68) b5
  have b197 : ¬ v 197 := u5x0 (d16878 v h) (neg2 b107) b116 (neg2 b17) (neg2 b6)
  exact u5x5 (d17224 v h) b5 b196 (neg2 b199) b198 b197

theorem d18780 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 19 ∨ ¬ v 41 ∨ ¬ v 199 ∨ ¬ v 107 ∨ v 5 ∨ v 42 ∨ ¬ v 17 ∨ v 69 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b199 : v 199 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b107 : v 107 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  exact u3x3 h.g29.c3749 (neg2 b198) (neg2 b72) b6

theorem d18781 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 27 ∨ v 79 ∨ v 80 ∨ v 290 ∨ v 346 ∨ v 374 ∨ ¬ v 189 ∨ ¬ v 43 ∨ v 3 ∨ v 77 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b42 : ¬ v 42 := u4x2 h.g6.c540 (neg2 b26) (neg2 b27) (neg2 b43)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b34 : ¬ v 34 := u4x2 h.g6.c512 (neg2 b26) (neg2 b27) (neg2 b35)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b6 : v 6 := u11x0 (d18780 v h) b19 (neg2 b41) (neg2 b199) (neg2 b107) b5 b42 (neg2 b17) b69 (neg2 b70) b18
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b36 : ¬ v 36 := u4x3 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35)
  exact u7x7 (d17844 v h) b80 b44 (neg2 b43) b36 (neg2 b35) b77 b79

theorem d18782 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 189 ∨ ¬ v 43 ∨ v 33 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b5 : v 5 := u13x0 (d18781 v h) (neg2 b27) b79 b80 b290 b346 b374 (neg2 b189) (neg2 b43) b3 b77 b106 b18
  have b2 : ¬ v 2 := u4x0 h.g0.c64 (neg2 b5) (neg2 b26) (neg2 b27)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b34 : ¬ v 34 := u8x1 (d12581 v h) b68 (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b10 : v 10 := u5x1 h.g10.c1093 b3 (neg2 b70) b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b194 : ¬ v 194 := u5x3 h.g34.c4423 b2 b34 b153 b225
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b38 : v 38 := u5x2 h.g17.c2023 b36 b77 b79 b80
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b12 : ¬ v 12 := u4x1 h.g3.c275 (neg2 b10) (neg2 b37) (neg2 b38)
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b46 : v 46 := u5x2 h.g41.c5522 b12 b122 b194 b230
  exact u4x4 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43) (neg2 b46)

theorem d18783 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 9 ∨ ¬ v 29 ∨ ¬ v 73 ∨ v 127 ∨ ¬ v 26 ∨ ¬ v 189 ∨ ¬ v 43 ∨ v 3 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b127 : ¬ v 127 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b53 : v 53 := u5x3 h.g40.c5158 b9 b37 b153 b225
  have b208 : ¬ v 208 := u5x3 h.g39.c5155 b9 b37 b153 b225
  have b50 : ¬ v 50 := u4x2 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b53)
  have b283 : ¬ v 283 := u2x0 h.g46.c6611 b208
  have b230 : ¬ v 230 := u5x4 h.g35.c4463 b18 b127 (neg2 b158) b50
  have b235 : v 235 := u5x4 h.g35.c4462 b18 b127 (neg2 b158) b50
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b19 : v 19 := u6x0 (d16926 v h) (neg2 b235) (neg2 b73) b282 b283 b281
  exact u4x4 h.g5.c422 (neg2 b17) (neg2 b19) (neg2 b41) (neg2 b43)

theorem d18784 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 6 ∨ ¬ v 2 ∨ v 196 ∨ v 124 ∨ v 160 ∨ v 27 ∨ ¬ v 26 ∨ v 290 ∨ v 346 ∨ v 374 ∨ ¬ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b196 : ¬ v 196 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b160 : ¬ v 160 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b290 : ¬ v 290 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b346 : ¬ v 346 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b13 : v 13 := u4x2 (d7877 v h) b76 b74 b5
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b31 : ¬ v 31 := u4x3 h.g0.c68 (neg2 b2) (neg2 b13) (neg2 b26)
  have b71 : ¬ v 71 := u3x1 h.g22.c3145 (neg2 b107) b6
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b73 : v 73 := u5x1 h.g14.c1686 b27 b74 b31 b76
  have b29 : v 29 := u5x1 h.g15.c1740 b27 b74 b31 b76
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b37 : v 37 := u10x0 (d18783 v h) b9 (neg2 b29) (neg2 b73) b127 (neg2 b26) (neg2 b189) (neg2 b43) b3 b18
  have b34 : ¬ v 34 := u4x2 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b37)
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b235 : ¬ v 235 := u6x1 (d16926 v h) b19 (neg2 b73) b282 b283 b281
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b38 : v 38 := u5x2 h.g15.c1861 b34 b69 b71 b72
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b21 : ¬ v 21 := u4x0 h.g5.c415 (neg2 b22) (neg2 b37) (neg2 b38)
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  exact u5x5 h.g40.c5266 b21 b127 b163 b53 b235

theorem d18785 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 34 ∨ ¬ v 2 ∨ v 27 ∨ ¬ v 26 ∨ v 79 ∨ v 80 ∨ ¬ v 189 ∨ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b244 : ¬ v 244 := u8x1 (d18777 v h) b29 (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b274 : v 274 := u3x1 (d16908 v h) b244 b275
  have b144 : ¬ v 144 := u2x0 (d8052 v h) b13
  have b4 : ¬ v 4 := u8x0 (d18768 v h) (neg2 b34) b13 (neg2 b2) (neg2 b8) b79 b80 b77
  have b216 : ¬ v 216 := u5x3 h.g43.c5805 b13 b39 b153 b225
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b180 : ¬ v 180 := u3x1 h.g46.c6543 (neg2 b274) b13
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b252 : v 252 := u4x3 h.g42.c5747 b144 b180 b216
  have b270 : ¬ v 270 := u3x0 h.g45.c6508 (neg2 b172) b29
  have b314 : ¬ v 314 := u3x0 h.g49.c6873 (neg2 b172) b29
  have b14 : v 14 := u3x2 h.g49.c6824 (neg2 b308) (neg2 b252)
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b28 : ¬ v 28 := u4x2 h.g3.c245 (neg2 b8) (neg2 b14) (neg2 b31)
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  exact u6x6 (d16982 v h) (neg2 b240) b28 b315 (neg2 b78) b314 b313

theorem d18786 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b27 : ¬ v 27 := u8x0 (d18782 v h) (neg2 b189) (neg2 b43) b33 b3 b25 b106 b18
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b29 : v 29 := u13x0 (d18785 v h) (neg2 b34) (neg2 b2) b27 (neg2 b26) b79 b80 (neg2 b189) b76 b3 b25 (neg2 b70) b74
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b83 : ¬ v 83 := u5x3 h.g16.c1981 b35 b37 b74 b76
  have b13 : ¬ v 13 := u4x1 h.g1.c96 (neg2 b2) (neg2 b34) (neg2 b39)
  have b115 : ¬ v 115 := u2x0 h.g23.c3209 b83
  have b4 : ¬ v 4 := u8x0 (d18768 v h) (neg2 b34) b13 (neg2 b2) (neg2 b8) b79 b80 b77
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b41 : v 41 := u4x2 (d11056 v h) (neg2 b189) b4 b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b188 : ¬ v 188 := u3x0 h.g28.c3686 (neg2 b84) b33
  have b71 : v 71 := u7x1 (d15161 v h) b72 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b187 : v 187 := u5x3 (d17223 v h) b25 (neg2 b78) b188 (neg2 b189)
  exact u3x3 h.g28.c3675 (neg2 b187) (neg2 b71) b3

theorem d18787 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ ¬ v 189 ∨ v 261 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b244 : ¬ v 244 := u8x1 (d18777 v h) b29 (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b274 : v 274 := u3x1 (d16908 v h) b244 b275
  have b172 : v 172 := u2x1 h.g46.c6537 (neg2 b274)
  have b270 : ¬ v 270 := u3x0 h.g45.c6508 (neg2 b172) b29
  have b314 : ¬ v 314 := u3x0 h.g49.c6873 (neg2 b172) b29
  have b272 : v 272 := u4x2 (d17600 v h) b25 b270 (neg2 b189)
  have b248 : v 248 := u5x0 (d16978 v h) b315 (neg2 b78) b314 b313
  have b240 : v 240 := u2x1 h.g46.c6520 (neg2 b272)
  have b30 : v 30 := u3x2 h.g46.c6525 (neg2 b272) (neg2 b248)
  have b28 : v 28 := u6x1 (d16982 v h) (neg2 b240) b315 (neg2 b78) b314 b313
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b7 : ¬ v 7 := u4x1 h.g0.c65 (neg2 b2) (neg2 b26) (neg2 b28)
  exact u4x4 (d7916 v h) b80 b7 b79 b11

theorem d18788 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 41 ∨ v 42 ∨ v 6 ∨ ¬ v 17 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b71 : ¬ v 71 := u5x3 h.g11.c1168 b6 b10 b74 b76
  exact u7x7 (d15161 v h) b72 b71 b18 b42 b69 (neg2 b41) (neg2 b17)

theorem d18789 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 2 ∨ ¬ v 189 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b29 : v 29 := u9x0 (d18787 v h) (neg2 b2) (neg2 b26) (neg2 b8) b79 b80 (neg2 b189) b261 b25
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b136 : ¬ v 136 := u2x0 (d8050 v h) b9
  have b281 : ¬ v 281 := u2x0 h.g46.c6595 b136
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u8x0 (d18782 v h) (neg2 b189) (neg2 b43) b33 b3 b25 b106 b18
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b124 : ¬ v 124 := u3x0 h.g23.c3271 (neg2 b78) b27
  have b160 : ¬ v 160 := u3x0 h.g26.c3503 (neg2 b78) b27
  have b290 : ¬ v 290 := u3x0 h.g47.c6670 (neg2 b189) b33
  have b346 : ¬ v 346 := u3x0 h.g52.c7134 (neg2 b189) b33
  have b374 : ¬ v 374 := u3x0 h.g55.c7366 (neg2 b189) b33
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b282 : ¬ v 282 := u3x0 h.g46.c6605 (neg2 b158) b18
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b5 : v 5 := u17x0 (d18784 v h) b6 (neg2 b2) b196 b124 b160 b27 (neg2 b26) b290 b346 b374 (neg2 b189) (neg2 b43) b76 b3 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b34 : ¬ v 34 := u10x0 (d18786 v h) (neg2 b5) (neg2 b2) (neg2 b189) b33 b76 b3 b25 b74 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b289 : ¬ v 289 := u3x0 h.g47.c6663 (neg2 b158) b34
  have b345 : ¬ v 345 := u3x0 h.g52.c7127 (neg2 b158) b34
  have b373 : ¬ v 373 := u3x0 h.g55.c7359 (neg2 b158) b34
  have b230 : ¬ v 230 := u9x0 (d10509 v h) b346 b374 b290 b82 b345 b373 b289 b34
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b10 : v 10 := u9x0 (d18788 v h) (neg2 b41) b42 b6 (neg2 b17) b76 b3 b74 b18
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b50 : v 50 := u5x3 h.g35.c4516 b18 b34 (neg2 b158) b235
  have b199 : v 199 := u5x3 h.g35.c4510 b18 b34 (neg2 b158) b235
  have b73 : v 73 := u7x0 (d18695 v h) (neg2 b50) (neg2 b26) (neg2 b2) b27 b76 b74
  have b283 : ¬ v 283 := u3x0 h.g47.c6614 (neg2 b199) b19
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b72 : ¬ v 72 := u8x0 (d18522 v h) (neg2 b75) (neg2 b73) b160 b124 b196 b19 b6
  have b22 : v 22 := u6x1 (d16927 v h) (neg2 b248) (neg2 b73) b282 b283 b281
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b46 : ¬ v 46 := u4x3 h.g5.c425 (neg2 b17) (neg2 b22) (neg2 b41)
  have b23 : v 23 := u12x2 (d18673 v h) b34 b281 (neg2 b73) (neg2 b157) (neg2 b75) b266 b282 b338 b19 b101 b81
  have b47 : v 47 := u5x3 h.g17.c2192 b42 b69 b46 b72
  exact u4x4 h.g5.c426 (neg2 b17) (neg2 b23) (neg2 b41) (neg2 b47)

theorem d18790 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ ¬ v 43 ∨ v 266 ∨ v 153 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b266 : ¬ v 266 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b5 : ¬ v 5 := u7x5 (d14860 v h) (neg2 b43) (neg2 b8) b79 b80 b77 (neg2 b6)
  have b44 : ¬ v 44 := u4x3 h.g3.c294 (neg2 b6) (neg2 b8) (neg2 b43)
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b267 : v 267 := u3x2 (d17361 v h) b127 b266
  have b199 : v 199 := u2x1 h.g45.c6479 (neg2 b267)
  have b35 : v 35 := u5x1 h.g36.c4667 b5 b153 (neg2 b199) b225
  have b36 : v 36 := u7x3 (d17844 v h) b80 b44 (neg2 b43) (neg2 b35) b77 b79
  exact u4x4 h.g3.c266 (neg2 b6) (neg2 b8) (neg2 b35) (neg2 b36)

theorem d18791 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 19 ∨ ¬ v 29 ∨ ¬ v 41 ∨ v 274 ∨ v 66 ∨ v 6 ∨ ¬ v 26 ∨ ¬ v 17 ∨ v 275 ∨ v 3 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b127 : ¬ v 127 := u2x0 (d8048 v h) b5
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b235 : ¬ v 235 := u4x3 (d16911 v h) b274 b275 b5
  have b199 : v 199 := u5x3 h.g35.c4456 b18 b127 (neg2 b158) b235
  have b50 : v 50 := u5x3 h.g35.c4462 b18 b127 (neg2 b158) b235
  have b198 : v 198 := u6x1 (d15678 v h) b5 (neg2 b199) (neg2 b70) b19 b6
  have b42 : v 42 := u11x6 (d18780 v h) b6 b19 (neg2 b41) (neg2 b199) (neg2 b107) b5 (neg2 b17) b69 (neg2 b70) b18
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g8.c701 (neg2 b41) (neg2 b42) (neg2 b50)
  have b68 : ¬ v 68 := u3x1 h.g29.c3748 (neg2 b198) b5
  exact u5x5 h.g19.c2466 b49 b53 b66 b67 b68

theorem d18792 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 34 ∨ ¬ v 29 ∨ v 2 ∨ v 6 ∨ v 27 ∨ ¬ v 26 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b10 : v 10 := u11x0 (d18685 v h) (neg2 b4) (neg2 b26) (neg2 b34) b2 b6 b27 b33 b76 b3 b74
  exact u4x4 h.g2.c234 (neg2 b4) (neg2 b10) (neg2 b26) (neg2 b29)

theorem d18794 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 42 ∨ v 339 ∨ v 337 ∨ ¬ v 22 ∨ ¬ v 11 ∨ ¬ v 10 ∨ v 4 ∨ ¬ v 5 ∨ ¬ v 244 ∨ v 2 ∨ ¬ v 43 ∨ v 3 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b338 : ¬ v 338 := u3x0 h.g51.c7069 (neg2 b158) b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b21 : v 21 := u6x1 (d17025 v h) (neg2 b244) b337 b338 b339 (neg2 b75)
  have b72 : ¬ v 72 := u4x1 (d13114 v h) b4 b156 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b12 : ¬ v 12 := u4x1 h.g2.c219 (neg2 b10) (neg2 b21) (neg2 b22)
  have b71 : v 71 := u7x0 (d15736 v h) b2 (neg2 b5) b42 (neg2 b43) b72 b69
  exact u7x7 (d14521 v h) b3 b4 b12 (neg2 b11) (neg2 b157) (neg2 b71) b46

theorem d18795 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 44 ∨ ¬ v 11 ∨ v 37 ∨ ¬ v 5 ∨ v 79 ∨ v 80 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b38 : ¬ v 38 := u4x3 h.g1.c100 (neg2 b5) (neg2 b11) (neg2 b35)
  have b36 : ¬ v 36 := u4x1 h.g7.c630 (neg2 b35) (neg2 b43) (neg2 b44)
  exact u5x5 h.g17.c2077 b36 b37 b38 b79 b80

theorem d18796 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 5 ∨ ¬ v 41 ∨ v 2 ∨ v 6 ∨ v 27 ∨ ¬ v 26 ∨ v 79 ∨ v 80 ∨ v 315 ∨ v 271 ∨ ¬ v 17 ∨ v 307 ∨ v 331 ∨ v 275 ∨ ¬ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b315 : ¬ v 315 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b271 : ¬ v 271 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b307 : ¬ v 307 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b4 : ¬ v 4 := u11x0 (d18792 v h) (neg2 b34) (neg2 b29) b2 b6 b27 (neg2 b26) b33 b76 b3 b74
  have b308 : v 308 := u6x2 (d16969 v h) b4 (neg2 b158) b305 b307 (neg2 b70)
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b28 : ¬ v 28 := u4x2 h.g2.c243 (neg2 b8) (neg2 b10) (neg2 b29)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b20 : ¬ v 20 := u4x1 h.g5.c423 (neg2 b17) (neg2 b41) (neg2 b44)
  have b240 : ¬ v 240 := u4x2 (d16910 v h) b274 b275 b7
  have b272 : ¬ v 272 := u2x0 h.g46.c6520 b240
  have b270 : v 270 := u4x3 (d17376 v h) b25 b271 b272
  have b314 : ¬ v 314 := u4x0 (d18775 v h) (neg2 b270) (neg2 b8) b261
  have b35 : ¬ v 35 := u8x0 (d18795 v h) (neg2 b44) (neg2 b11) b37 (neg2 b5) b79 b80 (neg2 b43)
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1984 b35 b37 b74 b76
  have b238 : ¬ v 238 := u3x0 h.g32.c4007 (neg2 b75) b20
  have b166 : ¬ v 166 := u3x0 h.g26.c3543 (neg2 b75) b20
  have b202 : ¬ v 202 := u3x0 h.g29.c3775 (neg2 b75) b20
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b68 : ¬ v 68 := u7x1 (d16844 v h) b7 (neg2 b78) b238 b202 b28 b166
  have b252 : ¬ v 252 := u6x0 (d16979 v h) b31 b315 (neg2 b78) b314 b313
  have b67 : v 67 := u5x3 h.g15.c1816 b33 b37 b66 b68
  exact u4x4 (d17006 v h) b252 (neg2 b67) b330 b331

theorem d18797 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 53 ∨ v 194 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 41 ∨ v 358 ∨ v 330 ∨ v 274 ∨ v 66 ∨ v 122 ∨ v 79 ∨ v 80 ∨ ¬ v 17 ∨ v 331 ∨ v 359 ∨ v 275 ∨ ¬ v 43 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b53 : ¬ v 53 := fun z => rejected (Or.inr (Or.inl z))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b122 : ¬ v 122 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b331 : ¬ v 331 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b359 : ¬ v 359 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b22 : v 22 := u7x2 (d14936 v h) b79 b46 (neg2 b41) b80 b77 (neg2 b17)
  have b12 : v 12 := u5x0 h.g41.c5523 b122 b46 b194 (neg2 b248)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b9 : ¬ v 9 := u4x0 h.g0.c23 (neg2 b11) (neg2 b10) (neg2 b12)
  have b30 : ¬ v 30 := u4x3 h.g3.c247 (neg2 b10) (neg2 b12) (neg2 b29)
  have b132 : ¬ v 132 := u2x0 (d8049 v h) b7
  have b67 : ¬ v 67 := u5x2 (d17010 v h) (neg2 b244) b9 b330 b331
  have b68 : ¬ v 68 := u5x2 (d17059 v h) (neg2 b244) b9 b359 b358
  have b54 : v 54 := u5x3 h.g42.c5691 b30 b132 b46 (neg2 b248)
  have b49 : v 49 := u5x0 h.g19.c2466 b53 b66 b67 b68
  exact u4x4 h.g5.c453 (neg2 b17) (neg2 b22) (neg2 b49) (neg2 b54)

theorem d18798 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b189 : v 189 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b266 : ¬ v 266 := u3x0 h.g45.c6473 (neg2 b158) b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b275 : ¬ v 275 := u2x1 (d16338 v h) (neg2 b189)
  have b359 : ¬ v 359 := u2x1 (d16343 v h) (neg2 b189)
  have b331 : ¬ v 331 := u2x1 (d16345 v h) (neg2 b189)
  have b307 : ¬ v 307 := u3x0 h.g48.c6811 (neg2 b189) b3
  have b17 : v 17 := u3x0 (d10849 v h) (neg2 b189) b266
  have b271 : ¬ v 271 := u3x0 h.g45.c6513 (neg2 b189) b25
  have b315 : ¬ v 315 := u3x0 h.g49.c6877 (neg2 b189) b25
  have b80 : ¬ v 80 := u5x0 (d18764 v h) (neg2 b189) b33 b3 b25
  have b79 : ¬ v 79 := u5x0 (d18765 v h) (neg2 b189) b33 b3 b25
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b26 : v 26 := u3x0 (d12742 v h) b101 (neg2 b78)
  have b27 : ¬ v 27 := u8x0 (d18782 v h) (neg2 b189) (neg2 b43) b33 b3 b25 b106 b18
  have b6 : ¬ v 6 := u8x0 (d18790 v h) (neg2 b8) b79 b80 (neg2 b43) b266 b153 b77
  have b2 : ¬ v 2 := u9x1 (d18789 v h) b6 (neg2 b189) b33 b76 b3 b25 b74 b18
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b358 : ¬ v 358 := u2x1 (d12939 v h) b2
  have b230 : ¬ v 230 := u3x2 (d17385 v h) b275 b2
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b41 : v 41 := u4x2 (d7987 v h) b230 b3 (neg2 b189)
  have b29 : v 29 := u8x0 (d18777 v h) (neg2 b244) (neg2 b78) (neg2 b8) b315 b271 b261 b25
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b5 : v 5 := u13x0 (d18791 v h) b19 (neg2 b29) (neg2 b41) b274 b66 b6 (neg2 b26) (neg2 b17) b275 b3 b106 b18
  have b34 : ¬ v 34 := u22x0 (d18796 v h) (neg2 b5) (neg2 b41) b2 b6 b27 (neg2 b26) b79 b80 b315 b271 (neg2 b17) b307 b331 b275 (neg2 b43) b33 b76 b3 b25 (neg2 b70) b74
  have b50 : v 50 := u5x3 h.g35.c4435 b2 b34 (neg2 b158) b225
  have b194 : ¬ v 194 := u5x3 h.g34.c4423 b2 b34 b153 b225
  have b53 : ¬ v 53 := u4x3 h.g6.c570 (neg2 b26) (neg2 b29) (neg2 b50)
  have b308 : ¬ v 308 := u19x0 (d18797 v h) b53 b194 (neg2 b5) (neg2 b29) (neg2 b41) b358 b330 b274 b66 b122 b79 b80 (neg2 b17) b331 b359 b275 (neg2 b43) b77
  have b4 : v 4 := u6x0 (d16969 v h) (neg2 b158) b308 b305 b307 (neg2 b70)
  have b176 : v 176 := u5x0 (d16964 v h) b308 b305 b307 (neg2 b70)
  have b52 : ¬ v 52 := u4x3 h.g3.c317 (neg2 b4) (neg2 b8) (neg2 b50)
  have b12 : v 12 := u3x1 (d12730 v h) (neg2 b176) b261
  have b54 : v 54 := u5x2 h.g20.c2673 b52 b77 b79 b80
  exact u4x4 h.g3.c319 (neg2 b4) (neg2 b12) (neg2 b50) (neg2 b54)

theorem d18799 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 275 ∨ ¬ v 41 ∨ ¬ v 244 ∨ ¬ v 17 ∨ v 230 ∨ v 4 ∨ v 37 ∨ v 79 ∨ v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : v 308 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b275 : ¬ v 275 := fun z => rejected (Or.inr (Or.inl z))
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b248 : v 248 := u2x1 h.g48.c6818 (neg2 b308)
  have b235 : ¬ v 235 := u3x1 h.g48.c6821 (neg2 b308) b6
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b11 : v 11 := u4x3 (d16913 v h) b274 b275 (neg2 b248)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b22 : v 22 := u7x2 (d14936 v h) b79 b46 (neg2 b41) b80 b77 (neg2 b17)
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b127 : v 127 := u7x1 (d17702 v h) b122 b46 b235 b230 b12 b18
  have b35 : ¬ v 35 := u4x0 h.g7.c630 (neg2 b36) (neg2 b43) (neg2 b44)
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b339 : ¬ v 339 := u3x0 h.g51.c7077 (neg2 b194) b18
  have b337 : ¬ v 337 := u3x0 h.g51.c7062 (neg2 b127) b19
  have b75 : v 75 := u5x3 h.g16.c1978 b35 b37 b74 b76
  exact u15x15 (d18794 v h) (neg2 b75) b42 b339 b337 (neg2 b22) (neg2 b11) (neg2 b10) b4 (neg2 b5) (neg2 b244) b2 (neg2 b43) b3 (neg2 b70) b18

theorem d18800 (v : Nat → Prop) (h : Inputs v) : v 308 ∨ ¬ v 244 ∨ v 230 ∨ v 45 ∨ ¬ v 9 ∨ v 4 ∨ v 37 ∨ v 79 ∨ v 80 ∨ v 6 ∨ v 2 ∨ v 3 ∨ v 77 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b308 : ¬ v 308 := fun z => rejected (Or.inl z)
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b194 : ¬ v 194 := u5x1 (d9995 v h) b4 b305 b308 b2
  have b307 : v 307 := u6x4 (d16969 v h) b4 (neg2 b158) b308 b305 (neg2 b70)
  have b10 : v 10 := u5x0 h.g40.c5251 b37 b45 b194 b230
  have b199 : ¬ v 199 := u3x1 h.g48.c6813 (neg2 b307) b6
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b21 : v 21 := u5x0 h.g40.c5315 b37 b163 b199 (neg2 b244)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b20 : ¬ v 20 := u4x2 h.g2.c215 (neg2 b8) (neg2 b10) (neg2 b21)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u5x5 h.g13.c1454 b20 b77 b22 b79 b80

theorem d18801 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 244 ∨ ¬ v 17 ∨ v 230 ∨ v 4 ∨ v 37 ∨ v 79 ∨ v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b308 : v 308 := u14x0 (d18800 v h) (neg2 b244) b230 b45 (neg2 b9) b4 b37 b79 b80 b6 b2 b3 b77 (neg2 b70)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b275 : v 275 := u20x1 (d18799 v h) (neg2 b308) (neg2 b41) (neg2 b244) (neg2 b17) b230 b4 b37 b79 b80 (neg2 b5) b6 b2 b189 (neg2 b43) b76 b3 b77 b74 b18
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b21 : v 21 := u5x0 h.g40.c5318 b37 b163 (neg2 b208) (neg2 b244)
  have b22 : ¬ v 22 := u4x3 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b21)
  exact u7x7 (d14936 v h) b79 b46 b22 (neg2 b41) b80 b77 (neg2 b17)

theorem d18802 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 17 ∨ v 230 ∨ v 4 ∨ v 37 ∨ v 79 ∨ v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b244 : v 244 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b308 : v 308 := u14x0 (d18800 v h) (neg2 b244) b230 b45 (neg2 b9) b4 b37 b79 b80 b6 b2 b3 b77 (neg2 b70)
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b41 : ¬ v 41 := u18x0 (d18801 v h) (neg2 b244) (neg2 b17) b230 b4 b37 b79 b80 (neg2 b5) b6 b2 b189 (neg2 b43) b76 b3 b77 b74 b18
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b71 : ¬ v 71 := u6x0 (d11220 v h) b41 b4 b122 b3 b12
  have b72 : ¬ v 72 := u5x1 (d11181 v h) b4 (neg2 b194) b3 b12
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d18803 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 230 ∨ ¬ v 9 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ ¬ v 5 ∨ v 2 ∨ ¬ v 43 := by
  apply Classical.byContradiction
  intro rejected
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b194 : ¬ v 194 := u3x1 h.g46.c6547 (neg2 b275) b2
  have b10 : v 10 := u5x0 h.g40.c5200 b122 b45 (neg2 b208) b230
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b11 : v 11 := u4x3 (d7916 v h) b80 b7 b79
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  exact u5x5 h.g41.c5522 b12 b122 b46 b194 b230

theorem d18804 (v : Nat → Prop) (h : Inputs v) : v 230 ∨ v 4 ∨ v 37 ∨ v 27 ∨ ¬ v 29 ∨ v 79 ∨ v 80 ∨ ¬ v 5 ∨ v 6 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b230 : ¬ v 230 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b274 : ¬ v 274 := u2x1 (d12936 v h) b2
  have b275 : ¬ v 275 := u9x0 (d18803 v h) b230 (neg2 b9) (neg2 b8) b79 b80 (neg2 b5) b2 (neg2 b43)
  have b244 : v 244 := u3x0 (d16908 v h) b274 b275
  have b308 : v 308 := u14x0 (d18800 v h) (neg2 b244) b230 b45 (neg2 b9) b4 b37 b79 b80 b6 b2 b3 b77 (neg2 b70)
  have b17 : ¬ v 17 := u17x1 (d18802 v h) (neg2 b244) b230 b4 b37 b79 b80 (neg2 b5) b6 b2 b189 (neg2 b43) b76 b3 b77 b74 b18
  have b10 : v 10 := u3x2 h.g48.c6823 (neg2 b308) (neg2 b244)
  have b73 : ¬ v 73 := u2x0 (d7926 v h) b17
  have b14 : v 14 := u5x3 h.g10.c1117 b6 b73 b74 b76
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  exact u4x4 h.g3.c248 (neg2 b10) (neg2 b14) (neg2 b29) (neg2 b31)

theorem d18805 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 79 ∨ v 80 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b361 : ¬ v 361 := u2x0 (d8082 v h) b3
  have b305 : ¬ v 305 := u2x0 (d8068 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b4 : ¬ v 4 := u11x0 (d18792 v h) (neg2 b34) (neg2 b29) b2 b6 b27 (neg2 b26) b33 b76 b3 b74
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b230 : v 230 := u17x0 (d18804 v h) b4 b37 b27 (neg2 b29) b79 b80 (neg2 b5) b6 b2 b189 (neg2 b43) b76 b3 b77 b74 b18
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b307 : v 307 := u5x1 (d18693 v h) b4 (neg2 b230) b3 (neg2 b70)
  have b364 : ¬ v 364 := u3x0 h.g54.c7284 (neg2 b230) b4
  have b11 : v 11 := u5x4 (d16371 v h) (neg2 b230) b305 b2 b4
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b212 : v 212 := u2x1 h.g48.c6810 (neg2 b307)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b10 : v 10 := u3x2 h.g48.c6815 (neg2 b307) (neg2 b208)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b7 : ¬ v 7 := u4x0 h.g0.c19 (neg2 b9) (neg2 b8) (neg2 b10)
  have b12 : ¬ v 12 := u4x3 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b10)
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  have b363 : ¬ v 363 := u3x0 h.g54.c7280 (neg2 b212) b12
  have b71 : ¬ v 71 := u5x2 (d11202 v h) (neg2 b230) b4 b3 b12
  have b42 : ¬ v 42 := u4x2 h.g7.c625 (neg2 b34) (neg2 b36) (neg2 b44)
  have b72 : ¬ v 72 := u6x2 (d17066 v h) b4 (neg2 b158) b364 b363 b361
  exact u7x7 (d15736 v h) b71 b2 (neg2 b5) b42 (neg2 b43) b72 b69

theorem d18806 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 47 ∨ v 156 ∨ v 29 ∨ v 79 ∨ v 80 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b47 : ¬ v 47 := fun z => rejected (Or.inr (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : ¬ v 29 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b67 : v 67 := u5x3 h.g14.c1581 b25 b29 (neg2 b78) b68
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b42 : v 42 := u5x0 h.g17.c2193 b69 b46 b47 (neg2 b88)
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c625 (neg2 b34) (neg2 b42) (neg2 b44)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18807 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 79 ∨ v 80 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b29 : ¬ v 29 := u15x0 (d18805 v h) b79 b80 (neg2 b5) b6 (neg2 b26) b2 b189 (neg2 b43) b33 b76 b3 b77 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b75 : v 75 := u5x3 h.g15.c1734 b27 b29 b74 b76
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b39 : ¬ v 39 := u4x3 h.g6.c516 (neg2 b26) (neg2 b31) (neg2 b34)
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b47 : ¬ v 47 := u4x3 h.g1.c129 (neg2 b5) (neg2 b13) (neg2 b43)
  have b4 : v 4 := u14x0 (d18806 v h) b47 b156 b29 b79 b80 (neg2 b78) (neg2 b5) b2 b189 (neg2 b43) b3 b25 (neg2 b70)
  have b86 : ¬ v 86 := u6x0 (d18731 v h) b80 (neg2 b4) b79 b77 b101
  have b10 : v 10 := u11x0 (d18685 v h) (neg2 b4) (neg2 b26) (neg2 b34) b2 b6 b27 b33 b76 b3 b74
  have b37 : ¬ v 37 := u4x3 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b68 : v 68 := u5x4 h.g15.c1822 b33 b37 b66 b39
  exact u3x3 h.g25.c3483 (neg2 b157) (neg2 b68) b2

theorem d18808 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 80 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inl z))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b29 : ¬ v 29 := u15x0 (d18805 v h) b79 b80 (neg2 b5) b6 (neg2 b26) b2 b189 (neg2 b43) b33 b76 b3 b77 b74 b18
  have b27 : v 27 := u14x0 (d18807 v h) b79 b80 (neg2 b78) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b31 : ¬ v 31 := u7x0 (d18732 v h) (neg2 b34) (neg2 b5) (neg2 b26) (neg2 b27) b189 b153
  have b32 : v 32 := u5x4 h.g14.c1589 b25 b29 (neg2 b78) b31
  have b15 : ¬ v 15 := u4x1 h.g0.c74 (neg2 b5) (neg2 b27) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c517 (neg2 b26) (neg2 b32) (neg2 b34)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18809 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 230 ∨ v 46 ∨ v 31 ∨ ¬ v 67 ∨ ¬ v 78 ∨ v 2 ∨ v 261 ∨ v 313 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inl z))
  have b46 : ¬ v 46 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b261 : ¬ v 261 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b330 : ¬ v 330 := u2x1 (d12938 v h) b2
  have b122 : ¬ v 122 := u2x0 (d8047 v h) b2
  have b176 : ¬ v 176 := u3x0 (d12730 v h) b12 b261
  have b194 : v 194 := u5x3 h.g41.c5522 b12 b122 b46 b230
  have b212 : ¬ v 212 := u5x3 h.g41.c5525 b12 b122 b46 b230
  have b314 : ¬ v 314 := u2x0 h.g49.c6868 b176
  have b331 : ¬ v 331 := u3x0 h.g51.c7011 (neg2 b194) b2
  have b315 : ¬ v 315 := u2x0 h.g49.c6876 b212
  have b252 : ¬ v 252 := u6x0 (d16979 v h) b31 b315 (neg2 b78) b314 b313
  exact u4x4 (d17006 v h) b252 (neg2 b67) b330 b331

theorem d18810 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 8 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 9 ∨ v 6 ∨ v 189 ∨ v 76 ∨ v 153 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b7 : ¬ v 7 := u4x0 h.g0.c20 (neg2 b11) (neg2 b8) (neg2 b12)
  have b14 : v 14 := u5x3 h.g11.c1171 b6 b10 b74 b76
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  exact u4x4 h.g3.c273 (neg2 b8) (neg2 b14) (neg2 b36) (neg2 b39)

theorem d18811 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 19 ∨ ¬ v 157 ∨ v 31 ∨ ¬ v 67 ∨ ¬ v 9 ∨ ¬ v 73 ∨ v 233 ∨ v 72 ∨ ¬ v 84 ∨ v 4 ∨ v 37 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 163 ∨ ¬ v 34 ∨ v 2 ∨ ¬ v 43 ∨ v 3 ∨ v 313 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : ¬ v 12 := fun z => rejected (Or.inl z)
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inl z))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b31 : ¬ v 31 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b67 : v 67 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b34 : v 34 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b313 : ¬ v 313 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b71 : ¬ v 71 := u7x5 (d14521 v h) b3 b4 b12 (neg2 b11) (neg2 b157) b46
  have b230 : v 230 := u9x1 (d18809 v h) b12 b46 b31 (neg2 b67) (neg2 b78) b2 b261 b313
  have b35 : ¬ v 35 := u7x4 (d16532 v h) (neg2 b43) (neg2 b5) b72 (neg2 b34) b69 b71
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b275 : v 275 := u3x0 (d17385 v h) b2 (neg2 b230)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b21 : ¬ v 21 := u4x2 h.g0.c51 (neg2 b9) (neg2 b11) (neg2 b22)
  have b208 : v 208 := u2x1 h.g46.c6545 (neg2 b275)
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  exact u5x5 h.g40.c5317 b21 b37 b163 (neg2 b208) b235

theorem d18812 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 78 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b313 : ¬ v 313 := u2x0 (d8070 v h) b25
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u13x0 (d18808 v h) b80 (neg2 b78) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b29 : v 29 := u5x1 (d18730 v h) (neg2 b79) b66 b3 b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b4 : ¬ v 4 := u11x0 (d18792 v h) (neg2 b34) (neg2 b29) b2 b6 b27 (neg2 b26) b33 b76 b3 b74
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b39 : v 39 := u5x3 h.g15.c1823 b33 b37 b66 (neg2 b84)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b31 : ¬ v 31 := u4x1 h.g6.c516 (neg2 b26) (neg2 b34) (neg2 b39)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b12 : v 12 := u21x0 (d18811 v h) b19 (neg2 b157) b31 (neg2 b67) (neg2 b9) (neg2 b73) b233 b72 (neg2 b84) b4 b37 (neg2 b78) (neg2 b5) b163 (neg2 b34) b2 (neg2 b43) b3 b313 b18
  have b10 : ¬ v 10 := u4x2 h.g0.c23 (neg2 b9) (neg2 b11) (neg2 b12)
  have b8 : ¬ v 8 := u10x1 (d18810 v h) (neg2 b12) (neg2 b11) (neg2 b39) (neg2 b9) b6 b189 b76 b153 b74
  have b42 : v 42 := u9x2 (d18788 v h) b10 (neg2 b41) b6 (neg2 b17) b76 b3 b74 b18
  have b110 : ¬ v 110 := u3x0 h.g22.c3170 (neg2 b70) b8
  have b47 : ¬ v 47 := u4x3 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42)
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b44 : v 44 := u5x0 h.g18.c2355 b77 b46 b47 (neg2 b88)
  exact u4x4 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43) (neg2 b44)

theorem d18813 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b78 : v 78 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b80 : v 80 := u12x0 (d18812 v h) (neg2 b78) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b68 : v 68 := u8x0 (d12581 v h) (neg2 b34) (neg2 b26) (neg2 b78) b33 b67 b66 b25
  have b29 : v 29 := u5x1 h.g14.c1582 b25 (neg2 b78) b67 (neg2 b80)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b157 : ¬ v 157 := u3x0 h.g25.c3483 (neg2 b68) b2
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b4 : ¬ v 4 := u11x0 (d18792 v h) (neg2 b34) (neg2 b29) b2 b6 b27 (neg2 b26) b33 b76 b3 b74
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b156 : v 156 := u6x3 (d16889 v h) b4 (neg2 b70) b157 (neg2 b158) b154
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b87 : v 87 := u2x1 h.g25.c3474 (neg2 b156)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  exact u5x5 h.g17.c2191 b42 b69 b46 (neg2 b87) b48

theorem d18814 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b4 : ¬ v 4 := u11x0 (d18792 v h) (neg2 b34) (neg2 b29) b2 b6 b27 (neg2 b26) b33 b76 b3 b74
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b78 : ¬ v 78 := u11x0 (d18813 v h) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b79 : v 79 := u15x1 (d18805 v h) (neg2 b29) b80 (neg2 b5) b6 (neg2 b26) b2 b189 (neg2 b43) b33 b76 b3 b77 b74 b18
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b156 : ¬ v 156 := u3x0 h.g25.c3475 (neg2 b67) b2
  have b11 : v 11 := u4x2 (d13487 v h) (neg2 b67) b4 b2
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b23 : ¬ v 23 := u4x1 h.g5.c426 (neg2 b17) (neg2 b41) (neg2 b47)
  have b20 : v 20 := u5x0 h.g13.c1442 b77 b78 b23 b80
  have b22 : v 22 := u5x2 h.g12.c1379 b18 b69 b23 b72
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d18815 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b78 : ¬ v 78 := u11x0 (d18813 v h) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b80 : v 80 := u12x0 (d18814 v h) (neg2 b29) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b68 : v 68 := u5x4 h.g15.c1819 b33 b37 b66 (neg2 b83)
  have b40 : v 40 := u5x4 h.g15.c1821 b33 b37 b66 (neg2 b83)
  have b11 : v 11 := u4x2 (d7863 v h) b71 b2 (neg2 b68)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b48 : ¬ v 48 := u4x3 h.g7.c634 (neg2 b35) (neg2 b40) (neg2 b43)
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  exact u5x5 h.g17.c2188 b42 b69 b46 b71 b48

theorem d18816 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 6 ∨ ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b78 : ¬ v 78 := u11x0 (d18813 v h) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : ¬ v 29 := u11x0 (d18815 v h) (neg2 b5) b6 (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b79 : ¬ v 79 := u5x0 (d18730 v h) b29 b66 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d18817 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 26 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 33 ∨ v 3 ∨ v 25 ∨ v 106 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b106 : ¬ v 106 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b29 : v 29 := u5x1 h.g13.c1572 b25 b66 b67 b68
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  exact u4x4 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34) (neg2 b37)

theorem d18818 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ v 37 ∨ v 27 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 33 ∨ v 3 ∨ v 25 ∨ ¬ v 70 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b45 : ¬ v 45 := u4x3 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b43)
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : v 79 := u7x0 (d18720 v h) b80 (neg2 b5) (neg2 b6) b27 b77 (neg2 b70)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b14 : v 14 := u5x3 h.g10.c1090 b3 b10 b66 b68
  have b71 : ¬ v 71 := u5x3 h.g10.c1087 b3 b10 b66 b68
  have b11 : v 11 := u4x2 (d7865 v h) b72 (neg2 b67) b2
  have b47 : ¬ v 47 := u4x3 h.g3.c297 (neg2 b6) (neg2 b14) (neg2 b43)
  have b42 : v 42 := u7x3 (d15736 v h) b71 b2 (neg2 b5) (neg2 b43) b72 b69
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b44 : v 44 := u5x0 h.g19.c2408 b45 b46 b47 b80
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b36 : ¬ v 36 := u4x1 h.g7.c625 (neg2 b34) (neg2 b42) (neg2 b44)
  exact u5x5 h.g38.c4908 b7 b36 b153 b189 b225

theorem d18819 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ ¬ v 70 ∨ v 74 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b27 : ¬ v 27 := u6x4 (d16722 v h) (neg2 b26) (neg2 b34) b153 b189 (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g6.c514 (neg2 b26) (neg2 b29) (neg2 b34)
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b72 : ¬ v 72 := u3x0 (d16875 v h) b3 b10
  have b80 : v 80 := u12x0 (d18818 v h) b37 b27 (neg2 b6) (neg2 b5) b2 b189 (neg2 b43) b33 b3 b25 (neg2 b70)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b35 : v 35 := u5x0 h.g16.c1981 b37 b74 (neg2 b83) b76
  exact u7x7 (d16532 v h) (neg2 b43) (neg2 b5) b72 (neg2 b34) (neg2 b35) b69 b71

theorem d18820 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b5 : v 5 := u10x0 (d18817 v h) (neg2 b26) b2 b189 (neg2 b43) b33 b3 b25 b106 b18
  have b6 : v 6 := u10x1 (d18816 v h) (neg2 b5) (neg2 b26) b2 b33 b76 b3 b25 b74 b18
  have b29 : ¬ v 29 := u13x0 (d18819 v h) (neg2 b6) (neg2 b5) (neg2 b26) b2 b189 (neg2 b43) b33 b76 b3 b25 (neg2 b70) b74
  have b27 : v 27 := u10x4 (d18722 v h) b29 (neg2 b5) b66 (neg2 b6) b76 b3 b25 (neg2 b70) b74
  have b79 : ¬ v 79 := u5x0 (d18730 v h) b29 b66 b3 b25
  have b31 : ¬ v 31 := u7x0 (d18732 v h) (neg2 b34) (neg2 b5) (neg2 b26) (neg2 b27) b189 b153
  have b80 : ¬ v 80 := u5x4 h.g13.c1579 b25 b29 b66 b31
  have b8 : ¬ v 8 := u7x1 (d14860 v h) (neg2 b43) b79 b80 b77 (neg2 b5) (neg2 b6)
  exact u5x5 h.g11.c1201 b8 b77 (neg2 b70) b79 b80

theorem d18821 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 30 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 29 ∨ v 2 ∨ v 189 ∨ v 33 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b9 : v 9 := u5x0 h.g39.c5152 b37 b153 b189 b225
  have b67 : v 67 := u5x3 h.g15.c1817 b33 b37 b66 (neg2 b84)
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  exact u4x4 (d7865 v h) b72 (neg2 b67) b11 b2

theorem d18822 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 8 ∨ ¬ v 157 ∨ v 4 ∨ ¬ v 37 ∨ ¬ v 30 ∨ v 72 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 5 ∨ v 78 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : v 157 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b36 : ¬ v 36 := u4x2 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b37)
  have b12 : ¬ v 12 := u4x1 h.g3.c247 (neg2 b10) (neg2 b29) (neg2 b30)
  have b7 : v 7 := u5x0 h.g38.c4908 b36 b153 b189 b225
  have b39 : v 39 := u5x3 h.g16.c2011 b36 b77 b78 b80
  have b71 : ¬ v 71 := u7x5 (d14521 v h) b3 b4 b12 (neg2 b11) (neg2 b157) b46
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b42 : v 42 := u7x3 (d15736 v h) b71 b2 (neg2 b5) (neg2 b43) b72 b69
  have b47 : v 47 := u5x3 h.g18.c2336 b44 b77 b78 b80
  exact u4x4 h.g7.c628 (neg2 b34) (neg2 b39) (neg2 b42) (neg2 b47)

theorem d18823 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ ¬ v 11 ∨ v 72 ∨ v 68 ∨ v 80 ∨ v 6 ∨ v 78 ∨ v 66 ∨ v 76 ∨ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b10 : ¬ v 10 := fun z => rejected (Or.inl z)
  have b11 : v 11 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b72 : ¬ v 72 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b68 : ¬ v 68 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b75 : v 75 := u5x3 h.g11.c1174 b6 b10 (neg2 b70) b76
  have b67 : v 67 := u5x3 h.g10.c1084 b3 b10 b66 b68
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b20 : v 20 := u5x0 h.g13.c1439 b77 b78 (neg2 b75) b80
  have b7 : v 7 := u4x0 (d12032 v h) (neg2 b67) b112 b110
  exact u4x4 h.g0.c48 (neg2 b7) (neg2 b11) (neg2 b20) (neg2 b22)

theorem d18824 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 30 ∨ ¬ v 116 ∨ ¬ v 73 ∨ v 233 ∨ v 197 ∨ v 156 ∨ v 80 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 5 ∨ v 78 ∨ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 3 ∨ v 77 ∨ ¬ v 70 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : ¬ v 4 := fun z => rejected (Or.inl z)
  have b10 : v 10 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : v 30 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b116 : v 116 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b233 : ¬ v 233 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b70 : v 70 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b12 : ¬ v 12 := u4x1 h.g3.c247 (neg2 b10) (neg2 b29) (neg2 b30)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b46 : ¬ v 46 := u4x3 h.g1.c128 (neg2 b5) (neg2 b11) (neg2 b43)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b17 : v 17 := u2x1 (d7926 v h) (neg2 b73)
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b163 : ¬ v 163 := u3x0 (d12717 v h) b261 b6
  have b196 : ¬ v 196 := u3x0 h.g28.c3733 (neg2 b70) b6
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b157 : v 157 := u6x2 (d16889 v h) b4 (neg2 b70) b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u3x2 h.g23.c3222 (neg2 b116) (neg2 b88)
  have b19 : ¬ v 19 := u4x1 h.g5.c422 (neg2 b17) (neg2 b41) (neg2 b43)
  have b8 : ¬ v 8 := u16x1 (d18822 v h) (neg2 b10) (neg2 b157) b4 (neg2 b37) (neg2 b30) b72 b80 (neg2 b29) (neg2 b5) b78 b2 b189 (neg2 b43) b3 b77
  have b71 : ¬ v 71 := u7x5 (d14521 v h) b3 b4 b12 (neg2 b11) (neg2 b157) b46
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b35 : ¬ v 35 := u7x4 (d16532 v h) (neg2 b43) (neg2 b5) b72 (neg2 b34) b69 b71
  have b22 : v 22 := u5x2 h.g12.c1373 b18 b69 b71 b72
  have b39 : ¬ v 39 := u4x3 h.g3.c276 (neg2 b10) (neg2 b14) (neg2 b37)
  have b234 : ¬ v 234 := u3x0 h.g31.c3984 (neg2 b84) b35
  have b198 : ¬ v 198 := u3x0 h.g29.c3752 (neg2 b84) b35
  have b13 : v 13 := u5x0 h.g42.c5802 b39 b153 b189 b225
  have b235 : ¬ v 235 := u5x2 (d17276 v h) b19 (neg2 b73) b233 b234
  have b199 : ¬ v 199 := u6x3 (d17229 v h) b19 (neg2 b73) b196 b198 b197
  have b23 : ¬ v 23 := u4x3 h.g0.c54 (neg2 b11) (neg2 b13) (neg2 b22)
  exact u5x5 h.g43.c5964 b23 b39 b163 b199 b235

theorem d18825 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ v 6 ∨ ¬ v 5 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u8x0 (d18820 v h) b2 b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b156 : ¬ v 156 := u3x0 h.g25.c3478 (neg2 b79) b26
  have b197 : ¬ v 197 := u3x0 h.g28.c3743 (neg2 b79) b27
  have b233 : ¬ v 233 := u3x0 h.g31.c3975 (neg2 b79) b27
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b30 : v 30 := u5x2 h.g14.c1620 b26 b69 (neg2 b79) b72
  have b37 : v 37 := u9x0 (d18821 v h) (neg2 b30) b72 (neg2 b84) (neg2 b29) b2 b189 b33 b153
  have b38 : ¬ v 38 := u4x3 h.g6.c527 (neg2 b29) (neg2 b30) (neg2 b37)
  have b11 : v 11 := u5x0 h.g41.c5477 b38 b153 b189 b225
  have b10 : v 10 := u13x0 (d18823 v h) (neg2 b11) b72 b68 b80 b6 b78 b66 b76 b3 b77 (neg2 b70) b18
  have b4 : v 4 := u21x0 (d18824 v h) (neg2 b10) (neg2 b37) (neg2 b30) (neg2 b116) (neg2 b73) b233 b197 b156 b80 (neg2 b29) b6 (neg2 b5) b78 b2 b189 (neg2 b43) b3 b77 (neg2 b70) b18
  exact u4x4 h.g3.c262 (neg2 b4) (neg2 b10) (neg2 b34) (neg2 b37)

theorem d18826 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ v 6 ∨ ¬ v 5 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u8x0 (d18820 v h) b2 b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b80 : v 80 := u11x0 (d18825 v h) (neg2 b29) b6 (neg2 b5) b2 b33 b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b157 : ¬ v 157 := u3x0 h.g26.c3486 (neg2 b80) b26
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b79 : ¬ v 79 := u3x1 h.g23.c3213 (neg2 b115) b25
  have b35 : v 35 := u4x2 (d12617 v h) (neg2 b115) b110 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b107 : v 107 := u5x0 (d16165 v h) b111 b27 b110 b106
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b156 : v 156 := u5x2 (d16887 v h) b86 b157 (neg2 b158) b154
  exact u3x3 h.g25.c3477 (neg2 b156) (neg2 b75) b18

theorem d18827 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 110 ∨ v 66 ∨ v 3 ∨ v 25 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : ¬ v 29 := fun z => rejected (Or.inl z)
  have b110 : ¬ v 110 := fun z => rejected (Or.inr (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b79 : ¬ v 79 := u5x0 (d18730 v h) b29 b66 b3 b25
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b112 : v 112 := u4x3 (d17368 v h) b77 b110 b111
  have b80 : v 80 := u2x1 h.g22.c3184 (neg2 b112)
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b67 : v 67 := u5x3 h.g13.c1573 b25 b29 b66 (neg2 b80)
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  exact u2x2 (d16346 v h) (neg2 b115) (neg2 b67)

theorem d18828 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b26 : ¬ v 26 := u8x0 (d18820 v h) b2 b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b27 : ¬ v 27 := u8x4 (d18734 v h) (neg2 b29) (neg2 b5) b110 b26 b189 b3 b25
  have b6 : v 6 := u10x1 (d18826 v h) (neg2 b29) (neg2 b5) b2 b33 b76 b3 b25 b74 b18
  have b115 : ¬ v 115 := u6x2 (d13014 v h) b78 b25 (neg2 b6) (neg2 b70) (neg2 b5)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b80 : ¬ v 80 := u3x1 h.g23.c3221 (neg2 b116) b25
  have b8 : ¬ v 8 := u7x0 (d18201 v h) (neg2 b43) b77 b80 (neg2 b5) b78 (neg2 b6)
  have b35 : ¬ v 35 := u6x4 (d12346 v h) b80 b77 (neg2 b5) (neg2 b6) b78
  have b59 : ¬ v 59 := u7x2 (d17468 v h) b80 (neg2 b5) b78 b77 (neg2 b6) (neg2 b70)
  have b168 : ¬ v 168 := u3x2 (d12732 v h) b261 b8
  have b14 : v 14 := u5x3 h.g11.c1207 b8 b77 (neg2 b70) b80
  have b51 : v 51 := u5x3 h.g38.c4834 b27 b35 b168 b59
  exact u7x7 (d12263 v h) (neg2 b51) (neg2 b5) (neg2 b14) b77 b80 b78 (neg2 b6)

theorem d18829 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inl z))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b154 : ¬ v 154 := u2x0 (d7946 v h) b2
  have b66 : ¬ v 66 := u2x1 (d12930 v h) b2
  have b34 : v 34 := u5x1 h.g34.c4420 b2 b153 b189 b225
  have b26 : ¬ v 26 := u8x0 (d18820 v h) b2 b33 b76 b3 b25 b74 b18
  have b78 : ¬ v 78 := u3x2 (d12742 v h) b26 b101
  have b110 : ¬ v 110 := u2x0 h.g22.c3168 b78
  have b29 : v 29 := u5x0 (d18827 v h) b110 b66 b3 b25
  have b5 : ¬ v 5 := u8x0 (d18828 v h) b2 b33 b76 b3 b25 b74 b18
  have b67 : ¬ v 67 := u3x2 (d13988 v h) b5 b106
  have b107 : v 107 := u3x2 (d17352 v h) b5 b106
  have b35 : v 35 := u5x1 h.g36.c4664 b5 b153 b189 b225
  have b75 : v 75 := u2x1 h.g22.c3143 (neg2 b107)
  have b42 : ¬ v 42 := u4x2 h.g7.c624 (neg2 b34) (neg2 b35) (neg2 b43)
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b80 : ¬ v 80 := u3x1 h.g26.c3486 (neg2 b157) b26
  have b68 : ¬ v 68 := u3x1 h.g25.c3483 (neg2 b157) b2
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b37 : v 37 := u5x1 h.g15.c1816 b33 b66 b67 b68
  have b111 : v 111 := u4x2 (d17368 v h) b77 b110 b112
  have b27 : ¬ v 27 := u4x0 h.g6.c519 (neg2 b29) (neg2 b35) (neg2 b37)
  have b79 : v 79 := u2x1 h.g22.c3176 (neg2 b111)
  exact u3x3 h.g22.c3146 (neg2 b107) (neg2 b79) b27

theorem d18830 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 71 ∨ ¬ v 8 ∨ v 79 ∨ v 80 ∨ ¬ v 37 ∨ v 42 ∨ ¬ v 5 ∨ v 189 ∨ ¬ v 43 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b44 : v 44 := u5x0 h.g18.c2348 b77 b46 b79 b80
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b7 : ¬ v 7 := u4x1 h.g1.c126 (neg2 b5) (neg2 b43) (neg2 b44)
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b36 : v 36 := u5x1 h.g38.c4908 b7 b153 b189 b225
  exact u4x4 h.g3.c271 (neg2 b8) (neg2 b10) (neg2 b36) (neg2 b37)

theorem d18831 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 66 ∨ v 79 ∨ v 80 ∨ ¬ v 37 ∨ ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : ¬ v 66 := fun z => rejected (Or.inr (Or.inl z))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b46 : v 46 := u12x0 (d18830 v h) b71 (neg2 b8) b79 b80 (neg2 b37) b42 (neg2 b5) b189 (neg2 b43) b3 b77
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b7 : v 7 := u4x1 (d7916 v h) b80 b79 b11
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b45 : ¬ v 45 := u4x2 h.g7.c639 (neg2 b37) (neg2 b38) (neg2 b46)
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b41 : v 41 := u5x0 h.g17.c2142 b45 b66 b67 (neg2 b88)
  have b72 : v 72 := u7x0 (d15161 v h) b71 b18 b42 b69 (neg2 b41) (neg2 b17)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  exact u3x3 h.g26.c3484 (neg2 b157) (neg2 b72) b4

theorem d18832 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 79 ∨ v 6 ∨ v 80 ∨ ¬ v 37 ∨ ¬ v 75 ∨ v 34 ∨ ¬ v 5 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b66 : ¬ v 66 := fun z => rejected (Or.inl z)
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b115 : ¬ v 115 := u15x0 (d18831 v h) b66 b79 b80 (neg2 b37) (neg2 b75) (neg2 b5) (neg2 b2) b189 (neg2 b43) b76 b3 b77 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b68 : ¬ v 68 := u2x0 (d16350 v h) (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b22 : v 22 := u5x2 h.g12.c1376 b18 b69 (neg2 b75) b72
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b85 : v 85 := u2x1 h.g25.c3458 (neg2 b154)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b41 : v 41 := u2x1 (d7929 v h) (neg2 b85)
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b17 : ¬ v 17 := u7x6 (d15161 v h) b72 b71 b18 b42 b69 (neg2 b41)
  have b38 : v 38 := u5x2 h.g15.c1862 b34 b69 b71 (neg2 b84)
  have b21 : v 21 := u5x1 (d16877 v h) b74 b68 b66 b17
  exact u4x4 h.g5.c415 (neg2 b21) (neg2 b22) (neg2 b37) (neg2 b38)

theorem d18833 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 35 ∨ v 230 ∨ v 4 ∨ ¬ v 75 ∨ v 42 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b230 : ¬ v 230 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b192 : ¬ v 192 := u3x0 h.g28.c3709 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b17 : v 17 := u3x2 h.g23.c3212 (neg2 b115) (neg2 b75)
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b190 : ¬ v 190 := u3x0 h.g28.c3693 (neg2 b73) b18
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  have b88 : v 88 := u2x1 h.g25.c3482 (neg2 b157)
  have b72 : ¬ v 72 := u3x1 h.g26.c3484 (neg2 b157) b4
  have b193 : ¬ v 193 := u3x0 h.g28.c3720 (neg2 b88) b42
  have b41 : ¬ v 41 := u7x5 (d15161 v h) b72 b71 b18 b42 b69 (neg2 b17)
  have b194 : ¬ v 194 := u6x2 (d16896 v h) b4 (neg2 b70) b190 b192 b193
  exact u4x4 (d7984 v h) b230 b3 b41 b194

theorem d18834 (v : Nat → Prop) (h : Inputs v) : v 79 ∨ v 6 ∨ v 80 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : ¬ v 79 := fun z => rejected (Or.inl z)
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b9 : ¬ v 9 := u4x1 h.g0.c66 (neg2 b2) (neg2 b26) (neg2 b29)
  have b37 : v 37 := u5x1 h.g39.c5152 b9 b153 b189 b225
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b8 : v 8 := u5x0 h.g11.c1201 b77 (neg2 b70) b79 b80
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b66 : v 66 := u16x0 (d18832 v h) b79 b6 b80 (neg2 b37) (neg2 b75) b34 (neg2 b5) (neg2 b2) b189 (neg2 b43) b76 b3 b77 b74 b18
  have b7 : v 7 := u3x2 h.g22.c3169 (neg2 b110) (neg2 b66)
  have b44 : ¬ v 44 := u4x3 h.g1.c126 (neg2 b5) (neg2 b7) (neg2 b43)
  have b4 : ¬ v 4 := u4x2 h.g0.c9 (neg2 b2) (neg2 b7) (neg2 b8)
  have b46 : v 46 := u5x2 h.g18.c2348 b44 b77 b79 b80
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b115 : ¬ v 115 := u10x0 (d18833 v h) b35 b230 b4 (neg2 b75) b42 b76 b3 b74 b18
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b31 : v 31 := u5x3 h.g14.c1686 b27 b73 b74 b76
  have b39 : v 39 := u5x3 h.g16.c1930 b35 b73 b74 b76
  exact u4x4 h.g6.c528 (neg2 b29) (neg2 b31) (neg2 b37) (neg2 b39)

theorem d18835 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 156 ∨ v 86 ∨ v 34 ∨ v 27 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b79 : v 79 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b156 : ¬ v 156 := fun z => rejected (Or.inr (Or.inl z))
  have b86 : ¬ v 86 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b27 : ¬ v 27 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b115 : ¬ v 115 := u3x0 h.g23.c3213 (neg2 b79) b25
  have b73 : v 73 := u5x1 h.g14.c1683 b27 b74 (neg2 b79) b76
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b154 : ¬ v 154 := u3x0 h.g25.c3461 (neg2 b73) b18
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b157 : v 157 := u5x1 (d16887 v h) b86 b156 (neg2 b158) b154
  exact u3x3 h.g26.c3487 (neg2 b157) (neg2 b84) b34

theorem d18836 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 29 ∨ v 79 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 77 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  exact u15x15 (d18834 v h) b79 b6 b80 (neg2 b29) (neg2 b5) (neg2 b26) (neg2 b2) b189 (neg2 b43) b81 b76 b3 b77 b74 b18

theorem d18837 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ ¬ v 115 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 ∨ ¬ v 43 ∨ v 81 ∨ v 76 ∨ v 3 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b46 : ¬ v 46 := fun z => rejected (Or.inl z)
  have b115 : v 115 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b43 : v 43 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b71 : ¬ v 71 := u3x1 h.g23.c3211 (neg2 b115) b3
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b72 : v 72 := u5x4 h.g17.c2186 b42 b69 b46 b71
  have b48 : v 48 := u5x4 h.g17.c2188 b42 b69 b46 b71
  have b10 : v 10 := u3x2 (d16875 v h) (neg2 b72) b3
  have b15 : ¬ v 15 := u4x1 h.g1.c130 (neg2 b5) (neg2 b43) (neg2 b48)
  have b4 : ¬ v 4 := u4x0 h.g2.c234 (neg2 b10) (neg2 b26) (neg2 b29)
  have b40 : v 40 := u5x1 h.g44.c6127 b15 b153 b189 b225
  have b230 : ¬ v 230 := u12x0 (d18711 v h) b4 b34 (neg2 b75) (neg2 b26) (neg2 b2) b27 b81 b76 b3 b74 b18
  have b35 : ¬ v 35 := u4x0 h.g7.c634 (neg2 b40) (neg2 b43) (neg2 b48)
  exact u10x10 (d18833 v h) (neg2 b115) b35 b230 b4 (neg2 b75) b42 b76 b3 b74 b18

theorem d18838 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 11 ∨ ¬ v 80 ∨ v 30 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b80 : v 80 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b30 : ¬ v 30 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b174 : ¬ v 174 := u3x0 h.g27.c3593 (neg2 b75) b22
  have b246 : ¬ v 246 := u3x0 h.g32.c4057 (neg2 b75) b22
  have b210 : ¬ v 210 := u3x0 h.g29.c3825 (neg2 b75) b22
  exact u6x6 (d12537 v h) (neg2 b80) b210 b174 b246 b30 b11

theorem d18839 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b79 : ¬ v 79 := u10x0 (d18835 v h) b156 b86 b34 b27 b76 b3 b25 b74 b18
  have b82 : ¬ v 82 := u3x2 (d12727 v h) b34 b101
  have b124 : ¬ v 124 := u2x0 h.g23.c3267 b82
  have b160 : ¬ v 160 := u2x0 h.g26.c3499 b86
  have b81 : ¬ v 81 := u2x0 (d7928 v h) b33
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b30 : ¬ v 30 := u6x3 (d18185 v h) (neg2 b26) (neg2 b29) b153 (neg2 b2) b189
  have b80 : v 80 := u14x0 (d18836 v h) (neg2 b29) b79 (neg2 b5) (neg2 b26) (neg2 b2) b189 (neg2 b43) b81 b76 b3 b77 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b198 : ¬ v 198 := u3x0 h.g29.c3751 (neg2 b80) b27
  have b162 : ¬ v 162 := u3x0 h.g26.c3519 (neg2 b80) b27
  have b126 : ¬ v 126 := u3x0 h.g24.c3287 (neg2 b80) b27
  have b234 : ¬ v 234 := u3x0 h.g31.c3983 (neg2 b80) b27
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b83 : v 83 := u2x1 h.g23.c3209 (neg2 b115)
  have b46 : v 46 := u13x0 (d18837 v h) (neg2 b115) (neg2 b29) (neg2 b5) (neg2 b26) (neg2 b2) b189 (neg2 b43) b81 b76 b3 b74 b18
  have b11 : ¬ v 11 := u4x1 h.g1.c128 (neg2 b5) (neg2 b43) (neg2 b46)
  have b38 : v 38 := u5x1 h.g41.c5477 b11 b153 b189 b225
  have b35 : ¬ v 35 := u4x0 h.g7.c632 (neg2 b38) (neg2 b43) (neg2 b46)
  have b110 : v 110 := u4x1 (d12617 v h) (neg2 b115) b35 b25
  have b73 : v 73 := u5x1 h.g16.c1927 b35 b74 (neg2 b83) b76
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b22 : v 22 := u5x0 (d18838 v h) b11 (neg2 b80) b30 (neg2 b75)
  have b196 : ¬ v 196 := u3x0 h.g28.c3735 (neg2 b78) b27
  have b19 : ¬ v 19 := u4x0 h.g5.c436 (neg2 b22) (neg2 b43) (neg2 b46)
  exact u10x10 (d16227 v h) (neg2 b73) (neg2 b75) b126 b162 b234 b198 b19 b160 b196 b124

theorem d18840 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 31 ∨ ¬ v 26 ∨ ¬ v 2 ∨ v 189 ∨ v 153 := by
  apply Classical.byContradiction
  intro rejected
  have b32 : v 32 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b31 : v 31 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b189 : ¬ v 189 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b15 : ¬ v 15 := u4x1 h.g0.c69 (neg2 b2) (neg2 b26) (neg2 b32)
  have b40 : ¬ v 40 := u4x3 h.g6.c532 (neg2 b31) (neg2 b32) (neg2 b39)
  exact u5x5 h.g44.c6127 b15 b40 b153 b189 b225

theorem d18841 (v : Nat → Prop) (h : Inputs v) : v 80 ∨ ¬ v 5 ∨ ¬ v 26 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b80 : ¬ v 80 := fun z => rejected (Or.inl z)
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b29 : ¬ v 29 := u9x0 (d18839 v h) (neg2 b5) (neg2 b26) b33 b76 b3 b25 b74 b18
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b32 : ¬ v 32 := u6x0 (d18840 v h) (neg2 b31) (neg2 b26) (neg2 b2) b189 b153
  have b34 : ¬ v 34 := u8x0 (d18692 v h) (neg2 b26) (neg2 b2) b27 b189 b76 b153 b74
  have b106 : ¬ v 106 := u2x0 h.g22.c3135 b74
  have b101 : ¬ v 101 := u3x0 (d15309 v h) b106 b18
  have b43 : v 43 := u7x0 (d18779 v h) b33 b76 b3 b25 b74 b18
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b86 : ¬ v 86 := u3x2 (d12721 v h) b42 b101
  have b75 : v 75 := u8x0 (d18668 v h) (neg2 b26) (neg2 b2) (neg2 b43) b27 b74 b76 b18
  have b156 : ¬ v 156 := u3x0 h.g25.c3477 (neg2 b75) b18
  have b79 : ¬ v 79 := u10x0 (d18835 v h) b156 b86 b34 b27 b76 b3 b25 b74 b18
  have b111 : ¬ v 111 := u2x0 h.g22.c3176 b79
  have b261 : ¬ v 261 := u2x0 (d8054 v h) b3
  have b158 : v 158 := u2x1 (d12718 v h) b261
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b77 : ¬ v 77 := u2x0 (d7927 v h) b25
  have b70 : v 70 := u2x1 (d12720 v h) b101
  have b112 : ¬ v 112 := u2x0 h.g22.c3184 b80
  have b6 : ¬ v 6 := u7x3 (d18720 v h) b79 b80 (neg2 b5) b27 b77 (neg2 b70)
  have b110 : v 110 := u4x1 (d17368 v h) b77 b111 b112
  have b78 : v 78 := u2x1 h.g22.c3168 (neg2 b110)
  have b67 : v 67 := u5x3 h.g14.c1583 b25 b29 (neg2 b78) b32
  have b115 : ¬ v 115 := u2x0 (d16346 v h) (neg2 b67)
  have b116 : v 116 := u3x1 (d17105 v h) b3 b115
  have b84 : v 84 := u2x1 h.g23.c3217 (neg2 b116)
  have b72 : ¬ v 72 := u3x1 h.g23.c3219 (neg2 b116) b3
  have b157 : ¬ v 157 := u3x0 h.g26.c3487 (neg2 b84) b34
  have b154 : v 154 := u5x4 (d16887 v h) b86 b157 b156 (neg2 b158)
  have b73 : ¬ v 73 := u3x1 h.g25.c3461 (neg2 b154) b18
  have b71 : ¬ v 71 := u5x3 h.g10.c1114 b6 b73 b74 b76
  have b50 : ¬ v 50 := u7x1 (d18695 v h) b73 (neg2 b26) (neg2 b2) b27 b76 b74
  have b59 : ¬ v 59 := u7x0 (d10877 v h) (neg2 b2) b72 b71 (neg2 b43) (neg2 b5) b69
  have b58 : v 58 := u5x4 h.g35.c4527 b18 b34 b42 b50
  have b63 : v 63 := u5x3 h.g21.c2905 b59 b73 b74 b76
  exact u4x4 h.g7.c600 (neg2 b26) (neg2 b31) (neg2 b58) (neg2 b63)

theorem d18842 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 26 ∨ v 33 ∨ v 76 ∨ v 3 ∨ v 25 ∨ v 74 ∨ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b26 : v 26 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b76 : ¬ v 76 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b74 : ¬ v 74 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : ¬ v 18 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b225 : ¬ v 225 := u1x0 (d16647 v h) 
  have b2 : v 2 := u7x0 (d18829 v h) b33 b76 b3 b25 b74 b18
  have b189 : ¬ v 189 := u7x0 (d18798 v h) b33 b76 b3 b25 b74 b18
  have b153 : ¬ v 153 := u2x1 (d12924 v h) b3
  have b27 : ¬ v 27 := u4x3 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b26)
  have b29 : ¬ v 29 := u9x0 (d18839 v h) (neg2 b5) (neg2 b26) b33 b76 b3 b25 b74 b18
  have b31 : v 31 := u5x3 h.g15.c1740 b27 b29 b74 b76
  have b13 : ¬ v 13 := u4x1 h.g0.c68 (neg2 b2) (neg2 b26) (neg2 b31)
  have b39 : v 39 := u5x1 h.g42.c5802 b13 b153 b189 b225
  have b80 : v 80 := u9x0 (d18841 v h) (neg2 b5) (neg2 b26) b33 b76 b3 b25 b74 b18
  have b116 : ¬ v 116 := u3x0 h.g23.c3221 (neg2 b80) b25
  have b115 : v 115 := u3x2 (d17105 v h) b3 b116
  have b67 : ¬ v 67 := u2x1 (d16346 v h) (neg2 b115)
  have b30 : v 30 := u5x2 h.g14.c1591 b25 b29 b67 (neg2 b80)
  have b11 : ¬ v 11 := u4x1 h.g0.c67 (neg2 b2) (neg2 b26) (neg2 b30)
  have b38 : ¬ v 38 := u4x2 h.g6.c530 (neg2 b30) (neg2 b31) (neg2 b39)
  exact u5x5 h.g41.c5477 b11 b38 b153 b189 b225

theorem d18843 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 71 ∨ ¬ v 8 ∨ v 80 ∨ ¬ v 37 ∨ v 79 ∨ v 34 ∨ v 3 ∨ v 77 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b71 : ¬ v 71 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b80 : ¬ v 80 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b79 : ¬ v 79 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b77 : ¬ v 77 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b69 : ¬ v 69 := u2x0 (d7925 v h) b3
  have b36 : v 36 := u5x0 h.g17.c2023 b77 b38 b79 b80
  have b72 : v 72 := u5x4 h.g15.c1861 b34 b69 b38 b71
  have b10 : ¬ v 10 := u4x1 h.g3.c271 (neg2 b8) (neg2 b36) (neg2 b37)
  exact u3x3 (d16875 v h) (neg2 b72) b3 b10

end Cached8101.EightSquare
