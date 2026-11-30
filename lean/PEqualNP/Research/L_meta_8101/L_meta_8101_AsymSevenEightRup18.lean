import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightRup17

namespace Cached8101.AsymSevenEight

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem d11408 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 134 ∨ v 109 ∨ v 354 ∨ ¬ v 292 ∨ v 91 ∨ ¬ v 173 ∨ ¬ v 353 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b6 : v 6 := u3x2 h.g10.c907 (neg2 b173) (neg2 b92)
  have b358 : ¬ v 358 := u8x0 (d11407 v h) (neg2 b6) b243 b134 b109 (neg2 b292) b91 (neg2 b575)
  have b12 : v 12 := u6x0 (d10104 v h) (neg2 b92) b354 b355 (neg2 b353) b358
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b50 : v 50 := u3x2 h.g9.c773 (neg2 b138) (neg2 b97)
  have b54 : ¬ v 54 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  exact u6x6 (d9804 v h) b58 (neg2 b77) b132 b133 b49 b134

theorem d11409 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 51 ∨ ¬ v 35 ∨ ¬ v 3 ∨ v 134 ∨ v 124 ∨ v 91 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  exact u4x4 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51) (neg2 b54)

theorem d11410 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 158 ∨ v 159 ∨ v 124 ∨ v 123 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11411 (v : Nat → Prop) (h : Inputs v) : v 358 ∨ ¬ v 102 ∨ ¬ v 3 ∨ v 134 ∨ v 124 ∨ v 354 ∨ ¬ v 292 ∨ v 91 ∨ ¬ v 173 ∨ ¬ v 353 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b358 : ¬ v 358 := fun z => rejected (Or.inl z)
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b22 : v 22 := u6x0 (d10100 v h) (neg2 b93) b354 b355 (neg2 b353) b358
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b92 : ¬ v 92 := u6x1 (d10104 v h) b12 b354 b355 (neg2 b353) b358
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b6 : ¬ v 6 := u8x0 (d11409 v h) (neg2 b51) (neg2 b35) (neg2 b3) b134 b124 b91 (neg2 b575)
  have b99 : ¬ v 99 := u3x1 h.g16.c1418 (neg2 b292) b6
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b49 : v 49 := u6x4 (d9804 v h) b58 (neg2 b77) b132 b133 b134
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d11412 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 134 ∨ v 124 ∨ v 109 ∨ ¬ v 69 ∨ v 354 ∨ ¬ v 292 ∨ v 91 ∨ ¬ v 173 ∨ ¬ v 353 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b138 : ¬ v 138 := u10x0 (d11408 v h) b134 b109 b354 (neg2 b292) b91 (neg2 b173) (neg2 b353) (neg2 b18) (neg2 b575)
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b358 : v 358 := u12x0 (d11411 v h) (neg2 b102) (neg2 b3) b134 b124 b354 (neg2 b292) b91 (neg2 b173) (neg2 b353) (neg2 b18) (neg2 b575)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b6 : ¬ v 6 := u8x1 (d11407 v h) (neg2 b358) b243 b134 b109 (neg2 b292) b91 (neg2 b575)
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b51 : v 51 := u3x2 h.g16.c1422 (neg2 b292) (neg2 b104)
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b49 : v 49 := u6x4 (d9804 v h) b58 (neg2 b77) b132 b133 b134
  have b50 : v 50 := u6x5 (d9828 v h) b78 (neg2 b77) b168 b169 b167
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d11413 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 5 ∨ ¬ v 353 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : ¬ v 19 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b118 : ¬ v 118 := u2x0 h.g7.c678 b91
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b98 : ¬ v 98 := u3x1 h.g16.c1417 (neg2 b292) b5
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b243 : v 243 := u12x0 (d11412 v h) b134 b124 b109 (neg2 b69) b354 (neg2 b292) b91 (neg2 b173) (neg2 b353) (neg2 b18) (neg2 b575)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u5x5 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b95) (neg2 b94)

theorem d11414 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 19 ∨ ¬ v 173 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b35 : ¬ v 35 := u4x1 (d10755 v h) (neg2 b243) (neg2 b173) (neg2 b19)
  exact u3x3 h.g10.c909 (neg2 b173) (neg2 b95) b35

theorem d11415 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 38 ∨ v 98 ∨ ¬ v 19 ∨ v 91 ∨ ¬ v 173 ∨ v 70 ∨ ¬ v 353 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b22 : ¬ v 22 := u4x1 h.g4.c352 (neg2 b19) (neg2 b35) (neg2 b38)
  have b69 : v 69 := u5x3 (d10407 v h) b33 (neg2 b75) b68 b70
  have b354 : ¬ v 354 := u3x0 h.g21.c1897 (neg2 b73) b22
  exact u12x12 (d11412 v h) b243 b134 b124 b109 (neg2 b69) b354 (neg2 b292) b91 (neg2 b173) (neg2 b353) (neg2 b18) (neg2 b575)

theorem d11416 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 23 ∨ ¬ v 13 ∨ ¬ v 64 ∨ ¬ v 46 ∨ v 375 ∨ v 470 ∨ v 374 ∨ v 5 ∨ ¬ v 381 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : ¬ v 61 := fun z => rejected (Or.inl z)
  have b23 : ¬ v 23 := fun z => rejected (Or.inr (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b46 : v 46 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b470 : ¬ v 470 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b469 : v 469 := u5x4 (d9944 v h) b61 (neg2 b381) b23 b470
  have b373 : v 373 := u5x4 (d10304 v h) b5 (neg2 b377) b374 b375
  have b47 : v 47 := u2x1 h.g27.c2385 (neg2 b469)
  have b11 : v 11 := u3x2 h.g23.c2053 (neg2 b373) (neg2 b64)
  exact u4x4 h.g1.c138 (neg2 b11) (neg2 b13) (neg2 b46) (neg2 b47)

theorem d11417 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 546 ∨ ¬ v 14 ∨ ¬ v 13 ∨ ¬ v 542 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b10 : v 10 := u3x2 h.g31.c2740 (neg2 b546) (neg2 b347)
  exact u4x4 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b10) (neg2 b14)

theorem d11418 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ v 98 ∨ ¬ v 2 ∨ v 5 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : ¬ v 98 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b19 : v 19 := u7x0 (d11413 v h) b5 (neg2 b353) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b335 : ¬ v 335 := u3x1 h.g31.c2697 (neg2 b542) b5
  have b470 : ¬ v 470 := u2x0 h.g27.c2386 b335
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b292 : ¬ v 292 := u10x0 (d11415 v h) (neg2 b38) b98 (neg2 b19) b91 (neg2 b173) b70 (neg2 b353) (neg2 b18) (neg2 b575)
  have b291 : v 291 := u7x3 (d10023 v h) b5 (neg2 b84) b292 b289 b288 (neg2 b287)
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g4.c366 (neg2 b17) (neg2 b19) (neg2 b43)
  have b138 : ¬ v 138 := u3x0 h.g9.c772 (neg2 b96) b42
  have b69 : v 69 := u5x3 (d10410 v h) b41 (neg2 b76) b68 b70
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b46 : v 46 := u2x1 h.g8.c705 (neg2 b127)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b35 : ¬ v 35 := u4x0 h.g6.c520 (neg2 b38) (neg2 b43) (neg2 b46)
  have b22 : ¬ v 22 := u4x1 h.g4.c380 (neg2 b19) (neg2 b43) (neg2 b46)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b354 : ¬ v 354 := u3x0 h.g21.c1897 (neg2 b73) b22
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b358 : v 358 := u6x5 (d10100 v h) b22 (neg2 b93) b354 b355 (neg2 b353)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b100 : ¬ v 100 := u3x1 h.g21.c1927 (neg2 b358) b22
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b61 : v 61 := u10x0 (d11416 v h) b23 (neg2 b13) (neg2 b64) (neg2 b46) b375 b470 b374 b5 (neg2 b381)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  exact u4x4 h.g0.c28 (neg2 b13) (neg2 b15) (neg2 b14) (neg2 b16)

theorem d11419 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ ¬ v 2 ∨ v 5 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : ¬ v 98 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b19 : v 19 := u7x0 (d11413 v h) b5 (neg2 b353) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b38 : ¬ v 38 := u9x0 (d11418 v h) b98 (neg2 b2) b5 (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b354 : ¬ v 354 := u3x0 h.g21.c1899 (neg2 b75) b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b158 : v 158 := u7x1 (d11410 v h) b38 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b22 : v 22 := u6x0 (d10100 v h) (neg2 b93) b354 b355 (neg2 b353) b358
  have b92 : v 92 := u2x1 h.g9.c830 (neg2 b158)
  have b6 : ¬ v 6 := u9x2 (d11403 v h) (neg2 b22) (neg2 b19) b243 (neg2 b92) b108 b258 (neg2 b353) (neg2 b575)
  exact u3x3 h.g10.c907 (neg2 b173) (neg2 b92) b6

theorem d11420 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b335 : ¬ v 335 := u3x1 h.g31.c2697 (neg2 b542) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b2 : v 2 := u7x0 (d11406 v h) b5 (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b19 : v 19 := u7x0 (d11413 v h) b5 (neg2 b353) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b98 : v 98 := u8x0 (d11419 v h) (neg2 b2) b5 (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b179 : ¬ v 179 := u2x0 h.g10.c930 (neg2 b98)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b292 : ¬ v 292 := u3x0 h.g16.c1417 (neg2 b98) b5
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b291 : v 291 := u7x3 (d10023 v h) b5 (neg2 b84) b292 b289 b288 (neg2 b287)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b443 : ¬ v 443 := u5x0 (d5499 v h) (neg2 b381) (neg2 b376) (neg2 b13) (neg2 b2)
  have b184 : ¬ v 184 := u2x0 h.g11.c943 b100
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b507 : ¬ v 507 := u2x0 h.g29.c2536 b379
  have b163 : ¬ v 163 := u2x0 h.g9.c845 (neg2 b96)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b69 : v 69 := u4x2 (d10549 v h) (neg2 b63) b68 b70
  have b42 : ¬ v 42 := u4x2 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b43)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b138 : ¬ v 138 := u3x0 h.g9.c772 (neg2 b96) b42
  have b299 : ¬ v 299 := u3x1 h.g26.c2312 (neg2 b445) b21
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b10 : ¬ v 10 := u4x2 h.g0.c24 (neg2 b9) (neg2 b13) (neg2 b14)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b347 : ¬ v 347 := u5x0 (d11417 v h) (neg2 b546) (neg2 b14) (neg2 b13) (neg2 b542)
  have b46 : v 46 := u2x1 h.g9.c843 (neg2 b162)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b35 : ¬ v 35 := u4x0 h.g6.c520 (neg2 b38) (neg2 b43) (neg2 b46)
  have b411 : v 411 := u5x4 (d10426 v h) (neg2 b63) b10 b414 b413
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : ¬ v 377 := u3x1 h.g24.c2167 (neg2 b411) b6
  exact u2x2 h.g26.c2275 b377 b61

theorem d11421 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 13 ∨ ¬ v 292 ∨ ¬ v 93 ∨ v 227 ∨ v 207 ∨ v 354 ∨ ¬ v 5 ∨ ¬ v 353 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b35 : v 35 := u3x2 h.g16.c1421 (neg2 b292) (neg2 b102)
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b22 : v 22 := u6x0 (d10100 v h) (neg2 b93) b354 b355 (neg2 b353) b358
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b20 : ¬ v 20 := u4x0 h.g4.c356 (neg2 b22) (neg2 b36) (neg2 b38)
  have b208 : v 208 := u5x2 (d10323 v h) (neg2 b98) b7 b207 b206
  exact u3x3 h.g12.c1046 (neg2 b208) (neg2 b93) b20

theorem d11422 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 13 ∨ ¬ v 292 ∨ v 227 ∨ v 207 ∨ ¬ v 173 ∨ v 354 ∨ ¬ v 5 ∨ ¬ v 353 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b102 : ¬ v 102 := u12x0 (d11421 v h) (neg2 b38) (neg2 b98) (neg2 b13) (neg2 b292) (neg2 b93) b227 b207 b354 (neg2 b5) (neg2 b353) (neg2 b575)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b35 : v 35 := u3x2 h.g10.c909 (neg2 b173) (neg2 b95)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b358 : ¬ v 358 := u3x0 h.g21.c1925 (neg2 b98) b11
  exact u6x6 (d10099 v h) b30 (neg2 b94) b354 b355 (neg2 b353) b358

theorem d11423 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 13 ∨ v 159 ∨ v 194 ∨ v 158 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b39 : ¬ v 39 := u4x3 h.g1.c96 (neg2 b2) (neg2 b13) (neg2 b34)
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c970 (neg2 b193) b39

theorem d11424 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 292 ∨ ¬ v 173 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b292 : v 292 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b102 : ¬ v 102 := u3x1 h.g16.c1421 (neg2 b292) b35
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  exact u2x2 h.g13.c1181 (neg2 b243) b95

theorem d11425 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 38 ∨ v 154 ∨ v 207 ∨ v 153 ∨ ¬ v 173 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b154 : ¬ v 154 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b153 : ¬ v 153 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d11426 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 6 ∨ ¬ v 5 ∨ ¬ v 542 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b70 : ¬ v 70 := u2x0 (d9092 v h) b6
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b137 : v 137 := u4x2 (d6263 v h) (neg2 b61) b68 b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b292 : v 292 := u7x2 (d10025 v h) b6 (neg2 b85) b291 b289 b288 (neg2 b287)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b100 : ¬ v 100 := u3x1 h.g16.c1419 (neg2 b292) b19
  have b99 : ¬ v 99 := u3x1 h.g16.c1418 (neg2 b292) b6
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b411 : v 411 := u5x4 (d10427 v h) (neg2 b61) b6 b414 b413
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b38 : v 38 := u8x0 (d11423 v h) (neg2 b13) b159 b194 b158 (neg2 b2) (neg2 b5) (neg2 b575)
  have b98 : ¬ v 98 := u11x1 (d11422 v h) (neg2 b38) (neg2 b13) (neg2 b292) b227 b207 (neg2 b173) b354 (neg2 b5) (neg2 b353) (neg2 b575)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b35 : v 35 := u4x0 (d11424 v h) (neg2 b292) (neg2 b173) b81
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b228 : ¬ v 228 := u2x0 h.g12.c1108 b39
  have b243 : ¬ v 243 := u9x0 (d11425 v h) (neg2 b38) b154 b207 b153 (neg2 b173) (neg2 b2) (neg2 b5) (neg2 b575)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b91 : v 91 := u12x7 (d11412 v h) b243 b134 b124 b109 (neg2 b69) b354 (neg2 b292) (neg2 b173) (neg2 b353) (neg2 b18) (neg2 b575)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b358 : v 358 := u6x5 (d10103 v h) b11 (neg2 b91) b354 b355 (neg2 b353)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b46 : v 46 := u3x2 h.g22.c1930 (neg2 b358) (neg2 b103)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b44 : ¬ v 44 := u4x2 h.g6.c524 (neg2 b36) (neg2 b38) (neg2 b46)
  have b208 : ¬ v 208 := u3x0 h.g12.c1044 (neg2 b91) b7
  exact u5x5 (d10314 v h) b44 (neg2 b103) b208 b207 b206

theorem d11427 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u6x0 (d11420 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b2 : ¬ v 2 := u7x0 (d11426 v h) b6 (neg2 b5) (neg2 b542) (neg2 b287) (neg2 b376) (neg2 b575)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b138 : v 138 := u4x3 (d10389 v h) b2 b137 b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  exact u3x3 h.g10.c907 (neg2 b173) (neg2 b92) b6

theorem d11428 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 217 ∨ v 208 ∨ ¬ v 38 ∨ ¬ v 92 ∨ ¬ v 173 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 353 ∨ v 212 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inl z))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b8 : ¬ v 8 := u4x1 h.g2.c238 (neg2 b6) (neg2 b35) (neg2 b36)
  have b354 : ¬ v 354 := u3x0 h.g21.c1895 (neg2 b57) b11
  have b358 : v 358 := u6x5 (d10104 v h) b12 (neg2 b92) b354 b355 (neg2 b353)
  have b219 : v 219 := u6x3 (d9860 v h) b80 (neg2 b72) b218 b8 b217
  have b30 : v 30 := u3x2 h.g21.c1928 (neg2 b358) (neg2 b101)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b27 : ¬ v 27 := u4x0 h.g5.c436 (neg2 b30) (neg2 b35) (neg2 b38)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b94 : ¬ v 94 := u3x1 h.g10.c908 (neg2 b173) b27
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b213 : ¬ v 213 := u2x0 h.g12.c1064 b94
  exact u6x6 (d9856 v h) b80 (neg2 b57) b7 b213 b212 b214

theorem d11431 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b354 : v 354 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b12 : v 12 := u3x2 h.g21.c1896 (neg2 b354) (neg2 b72)
  have b11 : v 11 := u3x2 h.g21.c1895 (neg2 b354) (neg2 b57)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d11432 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 138 ∨ ¬ v 84 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  exact u4x4 (d10389 v h) b2 b137 b136 b138

theorem d11433 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 169 ∨ ¬ v 2 ∨ ¬ v 12 ∨ v 168 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b54 : ¬ v 54 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b51)
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  exact u6x6 (d9828 v h) b78 (neg2 b77) b168 b169 b167 b50

theorem d11434 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ v 207 ∨ v 19 ∨ ¬ v 2 ∨ ¬ v 86 ∨ ¬ v 38 ∨ ¬ v 12 ∨ ¬ v 97 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 287 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b35 : ¬ v 35 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b38)
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b8 : ¬ v 8 := u4x0 h.g3.c244 (neg2 b12) (neg2 b36) (neg2 b38)
  have b99 : ¬ v 99 := u5x0 (d10320 v h) b8 b208 b207 b206
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b51 : ¬ v 51 := u8x0 (d11433 v h) b169 (neg2 b2) (neg2 b12) b168 (neg2 b6) (neg2 b5) (neg2 b575)
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b291 : ¬ v 291 := u3x0 h.g16.c1415 (neg2 b97) b51
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b292 : v 292 := u7x2 (d10024 v h) b19 (neg2 b86) b291 b289 b288 (neg2 b287)
  exact u3x3 h.g16.c1421 (neg2 b292) (neg2 b102) b35

theorem d11435 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 38 ∨ ¬ v 12 ∨ ¬ v 92 ∨ ¬ v 97 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : ¬ v 173 := fun z => rejected (Or.inl z)
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b35 : ¬ v 35 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b38)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b69 : v 69 := u3x1 (d4092 v h) b377 (neg2 b172)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b33 : ¬ v 33 := u4x2 h.g2.c229 (neg2 b3) (neg2 b12) (neg2 b38)
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b208 : v 208 := u12x0 (d11434 v h) b207 b19 (neg2 b2) (neg2 b86) (neg2 b38) (neg2 b12) (neg2 b97) (neg2 b6) (neg2 b5) (neg2 b287) (neg2 b575)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  exact u5x5 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)

theorem d11436 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 92 ∨ v 358 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b5 : v 5 := u6x0 (d11420 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b6 : v 6 := u6x0 (d11427 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b354 : ¬ v 354 := u4x0 (d11431 v h) (neg2 b6) (neg2 b5) (neg2 b575)
  have b12 : v 12 := u6x0 (d10104 v h) (neg2 b92) b354 b355 (neg2 b353) b358
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b35 : ¬ v 35 := u4x2 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b38)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b173 : v 173 := u12x0 (d11435 v h) (neg2 b38) (neg2 b12) (neg2 b92) (neg2 b97) (neg2 b6) (neg2 b5) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b18) (neg2 b575)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b95 : ¬ v 95 := u3x1 h.g10.c909 (neg2 b173) b35
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b22 : v 22 := u6x0 (d10100 v h) (neg2 b93) b354 b355 (neg2 b353) b358
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b19 : ¬ v 19 := u9x1 (d11403 v h) (neg2 b22) (neg2 b6) b243 (neg2 b92) b108 b258 (neg2 b353) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g4.c347 (neg2 b18) (neg2 b22) (neg2 b38)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b507 : ¬ v 507 := u3x0 h.g29.c2545 (neg2 b376) b34
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  exact u4x4 h.g1.c109 (neg2 b9) (neg2 b15) (neg2 b37) (neg2 b40)

theorem d11437 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 61 ∨ ¬ v 102 ∨ v 614 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b612 : v 612 := u5x3 (d10273 v h) b35 (neg2 b287) b614 (neg2 b102)
  exact u3x3 h.g39.c3439 (neg2 b612) (neg2 b61) b35

theorem d11438 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 39 ∨ ¬ v 33 ∨ ¬ v 102 ∨ v 614 ∨ v 70 ∨ ¬ v 12 ∨ ¬ v 97 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 142 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b39 : v 39 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b70 : ¬ v 70 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b35 : v 35 := u5x0 (d11437 v h) (neg2 b61) (neg2 b102) b614 (neg2 b287)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b3 : ¬ v 3 := u4x0 h.g2.c226 (neg2 b6) (neg2 b33) (neg2 b35)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b50 : v 50 := u3x2 h.g9.c773 (neg2 b138) (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b2 : ¬ v 2 := u4x0 h.g1.c148 (neg2 b5) (neg2 b50) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b54 : ¬ v 54 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b51)
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b98 : ¬ v 98 := u2x1 h.g9.c792 (neg2 b144)
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  exact u2x2 h.g8.c723 (neg2 b134) b98

theorem d11439 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 358 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b5 : v 5 := u6x0 (d11420 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b6 : v 6 := u6x0 (d11427 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b354 : ¬ v 354 := u4x0 (d11431 v h) (neg2 b6) (neg2 b5) (neg2 b575)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b12 : v 12 := u6x0 (d10104 v h) (neg2 b92) b354 b355 (neg2 b353) b358
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b91 : ¬ v 91 := u6x1 (d10103 v h) b11 b354 b355 (neg2 b353) b358
  have b70 : ¬ v 70 := u2x0 h.g7.c629 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b38 : ¬ v 38 := u8x0 (d11436 v h) (neg2 b92) b358 (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b122 : ¬ v 122 := u2x0 h.g8.c691 b38
  have b192 : ¬ v 192 := u2x0 h.g11.c967 b38
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b95 : ¬ v 95 := u6x1 (d10102 v h) b38 b354 b355 (neg2 b353) b358
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b33 : v 33 := u6x3 (d9796 v h) b58 (neg2 b75) b124 b123 b122
  have b158 : v 158 := u7x1 (d11410 v h) b38 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b61 : ¬ v 61 := u14x0 (d11438 v h) (neg2 b39) (neg2 b33) (neg2 b102) b614 b70 (neg2 b12) (neg2 b97) (neg2 b6) (neg2 b5) b142 (neg2 b287) (neg2 b18) (neg2 b575)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b22 : ¬ v 22 := u9x0 (d11403 v h) (neg2 b19) (neg2 b6) b243 (neg2 b92) b108 b258 (neg2 b353) (neg2 b575)
  have b35 : ¬ v 35 := u4x3 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b33)
  have b93 : ¬ v 93 := u6x1 (d10100 v h) b22 b354 b355 (neg2 b353) b358
  have b193 : v 193 := u6x2 (d9844 v h) b79 (neg2 b75) b194 b35 b192
  exact u2x2 h.g11.c968 (neg2 b193) b93

theorem d11440 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ ¬ v 61 ∨ ¬ v 2 ∨ v 158 ∨ v 358 ∨ v 354 ∨ ¬ v 5 ∨ ¬ v 353 ∨ ¬ v 287 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b38 : ¬ v 38 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b354 : ¬ v 354 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b614 : ¬ v 614 := u3x0 h.g39.c3458 (neg2 b353) b38
  have b95 : ¬ v 95 := u6x1 (d10102 v h) b38 b354 b355 (neg2 b353) b358
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b35 : v 35 := u5x0 (d11437 v h) (neg2 b61) (neg2 b102) b614 (neg2 b287)
  have b34 : v 34 := u6x5 (d9820 v h) b78 (neg2 b75) b158 b159 b157
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11442 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ v 592 ∨ ¬ v 2 ∨ ¬ v 97 ∨ ¬ v 5 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b592 : ¬ v 592 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b591 : v 591 := u5x4 (d10236 v h) b51 (neg2 b287) (neg2 b97) b592
  exact u2x2 (d8452 v h) (neg2 b591) b49

theorem d11444 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 243 ∨ v 257 ∨ v 91 ∨ ¬ v 35 ∨ ¬ v 3 ∨ v 252 ∨ ¬ v 2 ∨ ¬ v 97 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 247 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b65 : ¬ v 65 := u12x11 (d4296 v h) b95 (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81
  have b592 : ¬ v 592 := u2x0 h.g36.c3221 b65
  have b50 : ¬ v 50 := u8x0 (d11442 v h) b592 (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b17)
  have b591 : ¬ v 591 := u3x0 h.g36.c3215 (neg2 b376) b50
  have b51 : v 51 := u5x0 (d10236 v h) (neg2 b287) (neg2 b97) b592 b591
  have b134 : v 134 := u8x4 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b35) (neg2 b3) b124 b91 (neg2 b575)
  have b56 : v 56 := u2x1 h.g8.c725 (neg2 b134)
  have b98 : v 98 := u2x1 h.g8.c723 (neg2 b134)
  have b16 : ¬ v 16 := u4x1 h.g3.c298 (neg2 b6) (neg2 b51) (neg2 b56)
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  exact u6x6 (d9884 v h) b81 (neg2 b72) b254 b10 b252 b253

theorem d11445 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 7 ∨ ¬ v 36 ∨ v 124 ∨ v 91 ∨ ¬ v 35 ∨ v 207 ∨ ¬ v 3 ∨ ¬ v 97 ∨ ¬ v 6 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b134 : v 134 := u8x4 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b35) (neg2 b3) b124 b91 (neg2 b575)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b98 : v 98 := u2x1 h.g8.c723 (neg2 b134)
  have b208 : ¬ v 208 := u3x0 h.g12.c1049 (neg2 b97) b52
  exact u5x5 (d10323 v h) (neg2 b98) b7 b208 b207 b206

theorem d11446 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 61 ∨ ¬ v 2 ∨ ¬ v 97 ∨ ¬ v 5 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b592 : ¬ v 592 := u3x0 h.g36.c3225 (neg2 b61) b51
  have b591 : v 591 := u5x4 (d10236 v h) b51 (neg2 b287) (neg2 b97) b592
  have b50 : ¬ v 50 := u8x0 (d11442 v h) b592 (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b17)
  exact u3x3 h.g36.c3215 (neg2 b591) (neg2 b376) b50

theorem d11447 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ v 124 ∨ v 91 ∨ ¬ v 35 ∨ ¬ v 51 ∨ v 207 ∨ ¬ v 3 ∨ ¬ v 97 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inl z))
  have b91 : ¬ v 91 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  exact u11x11 (d11445 v h) (neg2 b51) b7 (neg2 b36) b124 b91 (neg2 b35) b207 (neg2 b3) (neg2 b97) (neg2 b6) (neg2 b575)

theorem d11448 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 38 ∨ v 207 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 2 ∨ v 358 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 353 ∨ v 247 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b354 : ¬ v 354 := u4x0 (d11431 v h) (neg2 b6) (neg2 b5) (neg2 b575)
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b51 : v 51 := u9x0 (d11446 v h) (neg2 b61) (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b91 : ¬ v 91 := u6x1 (d10103 v h) b11 b354 b355 (neg2 b353) b358
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  have b56 : v 56 := u2x1 h.g8.c725 (neg2 b134)
  have b40 : ¬ v 40 := u4x1 h.g6.c550 (neg2 b35) (neg2 b51) (neg2 b56)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b36 : ¬ v 36 := u11x0 (d11447 v h) b124 b91 (neg2 b35) (neg2 b51) b207 (neg2 b3) (neg2 b97) (neg2 b6) (neg2 b5) (neg2 b575)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  exact u15x15 (d11444 v h) b95 b243 b257 b91 (neg2 b35) (neg2 b3) b252 (neg2 b2) (neg2 b97) (neg2 b6) (neg2 b5) b247 (neg2 b287) (neg2 b376) (neg2 b575)

theorem d11449 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 35 ∨ v 90 ∨ v 207 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 542 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b95 : ¬ v 95 := u3x1 h.g12.c1047 (neg2 b208) b36
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  have b369 : v 369 := u5x4 (d10112 v h) b90 (neg2 b365) b367 b366
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b32 : v 32 := u3x2 h.g22.c2012 (neg2 b369) (neg2 b94)
  have b93 : ¬ v 93 := u3x1 h.g22.c2011 (neg2 b369) b24
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b27 : ¬ v 27 := u4x2 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b32)
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b291 : ¬ v 291 := u3x0 h.g16.c1413 (neg2 b94) b27
  exact u8x8 (d10797 v h) b173 (neg2 b17) b68 b289 b291 (neg2 b287) b292 (neg2 b66)

theorem d11450 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 36 ∨ v 49 ∨ v 50 ∨ ¬ v 51 ∨ ¬ v 38 ∨ v 217 ∨ v 168 ∨ v 133 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 212 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b52 : v 52 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b133 : ¬ v 133 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b7 : ¬ v 7 := u4x1 h.g1.c154 (neg2 b5) (neg2 b51) (neg2 b52)
  have b8 : ¬ v 8 := u4x1 h.g3.c294 (neg2 b6) (neg2 b51) (neg2 b52)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b134 : v 134 := u6x5 (d9804 v h) b58 (neg2 b77) b132 b133 b49
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  have b98 : v 98 := u2x1 h.g8.c723 (neg2 b134)
  have b99 : v 99 := u2x1 h.g10.c861 (neg2 b169)
  have b214 : ¬ v 214 := u2x0 h.g12.c1068 (neg2 b98)
  have b219 : ¬ v 219 := u2x0 h.g12.c1082 (neg2 b99)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d11451 (v : Nat → Prop) (h : Inputs v) : v 358 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b358 : ¬ v 358 := fun z => rejected (Or.inl z)
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b5 : v 5 := u6x0 (d11420 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b6 : v 6 := u6x0 (d11427 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b354 : ¬ v 354 := u4x0 (d11431 v h) (neg2 b6) (neg2 b5) (neg2 b575)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b97 : v 97 := u5x0 (d10098 v h) b354 b355 (neg2 b353) b358
  have b238 : ¬ v 238 := u2x0 h.g13.c1135 (neg2 b97)
  have b133 : ¬ v 133 := u2x0 h.g8.c721 (neg2 b97)
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b92 : ¬ v 92 := u7x0 (d11439 v h) b358 (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b38 : v 38 := u10x0 (d11440 v h) (neg2 b61) (neg2 b2) b158 b358 b354 (neg2 b5) (neg2 b353) (neg2 b287) (neg2 b575)
  have b51 : v 51 := u9x0 (d11446 v h) (neg2 b61) (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b35 : ¬ v 35 := u14x0 (d11448 v h) (neg2 b38) b207 (neg2 b3) (neg2 b137) (neg2 b2) b358 (neg2 b6) (neg2 b5) (neg2 b353) b247 (neg2 b287) (neg2 b376) (neg2 b575)
  have b36 : v 36 := u10x0 (d11449 v h) b35 b90 b207 (neg2 b2) (neg2 b5) (neg2 b542) (neg2 b287) (neg2 b18) (neg2 b575)
  have b52 : ¬ v 52 := u13x0 (d11450 v h) (neg2 b36) b49 b50 (neg2 b51) (neg2 b38) b217 b168 b133 (neg2 b6) (neg2 b5) b212 (neg2 b575)
  have b208 : ¬ v 208 := u3x0 h.g12.c1049 (neg2 b97) b52
  have b239 : v 239 := u6x5 (d9876 v h) b80 (neg2 b77) b52 b238 b237
  have b243 : ¬ v 243 := u4x0 (d10312 v h) b208 b207 b206
  have b56 : v 56 := u2x1 h.g13.c1139 (neg2 b239)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b15 : ¬ v 15 := u4x1 h.g1.c158 (neg2 b5) (neg2 b51) (neg2 b56)
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b365 : ¬ v 365 := u3x1 h.g31.c2701 (neg2 b542) b15
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d11452 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b34 : v 34 := u3x2 h.g29.c2545 (neg2 b507) (neg2 b376)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11453 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ v 546 ∨ v 10 ∨ ¬ v 9 ∨ v 335 ∨ v 443 ∨ ¬ v 61 ∨ ¬ v 3 ∨ v 35 ∨ ¬ v 104 ∨ ¬ v 5 ∨ v 521 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : ¬ v 335 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b522 : v 522 := u5x3 (d9983 v h) (neg2 b61) b379 b35 b521
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b619 : ¬ v 619 := u3x0 h.g39.c3512 (neg2 b376) b50
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b243 : v 243 := u5x2 (d10002 v h) (neg2 b104) b53 b242 b241
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b24 : v 24 := u3x2 h.g26.c2315 (neg2 b445) (neg2 b317)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  exact u6x6 (d10138 v h) (neg2 b317) b16 b546 b544 b543 (neg2 b85)

theorem d11454 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ v 35 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b288 : ¬ v 288 := u3x0 h.g16.c1392 (neg2 b75) b35
  have b358 : v 358 := u6x0 (d11451 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b6 : v 6 := u6x0 (d11427 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b5 : v 5 := u6x0 (d11420 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b19 : ¬ v 19 := u4x3 h.g2.c170 (neg2 b3) (neg2 b6) (neg2 b17)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b546 : ¬ v 546 := u3x0 h.g31.c2740 (neg2 b347) b10
  have b2 : ¬ v 2 := u14x0 (d11453 v h) b546 b10 (neg2 b9) b335 b443 (neg2 b61) (neg2 b3) b35 (neg2 b104) (neg2 b5) b521 (neg2 b376) (neg2 b575)
  have b70 : ¬ v 70 := u2x0 (d9096 v h) b2
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b51 : ¬ v 51 := u6x1 (d8252 v h) (neg2 b5) (neg2 b104) (neg2 b173) (neg2 b69) (neg2 b9)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b90 : ¬ v 90 := u7x1 (d10027 v h) b51 b292 b291 b289 b288 (neg2 b287)
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u5x5 (d10112 v h) b90 (neg2 b365) b367 b366 b369

theorem d11455 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 351 ∨ v 348 ∨ ¬ v 347 ∨ ¬ v 38 ∨ ¬ v 53 ∨ ¬ v 102 ∨ v 349 := by
  apply Classical.byContradiction
  intro rejected
  have b202 : v 202 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b349 : ¬ v 349 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b54 : v 54 := u2x1 h.g11.c995 (neg2 b202)
  have b90 : ¬ v 90 := u2x1 h.g11.c994 (neg2 b202)
  have b37 : ¬ v 37 := u4x0 h.g6.c555 (neg2 b38) (neg2 b53) (neg2 b54)
  have b352 : v 352 := u6x1 (d10091 v h) b90 (neg2 b347) b349 b351 b348
  exact u3x3 h.g21.c1883 (neg2 b352) (neg2 b102) b37

theorem d11456 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 38 ∨ v 243 ∨ ¬ v 173 ∨ ¬ v 92 ∨ ¬ v 69 ∨ ¬ v 104 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 542 ∨ v 142 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b204 : ¬ v 204 := u2x0 h.g11.c1000 (neg2 b104)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b9 : v 9 := u3x2 h.g31.c2699 (neg2 b542) (neg2 b347)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b51 : ¬ v 51 := u6x1 (d8252 v h) (neg2 b5) (neg2 b104) (neg2 b173) (neg2 b69) (neg2 b9)
  have b348 : ¬ v 348 := u3x0 h.g21.c1851 (neg2 b72) b10
  have b351 : ¬ v 351 := u3x0 h.g21.c1873 (neg2 b92) b10
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b202 : ¬ v 202 := u8x0 (d11455 v h) b351 b348 (neg2 b347) (neg2 b38) (neg2 b53) (neg2 b102) b349
  have b203 : v 203 := u6x2 (d9852 v h) b79 (neg2 b77) b204 b202 b51
  have b55 : v 55 := u2x1 h.g11.c998 (neg2 b203)
  have b13 : ¬ v 13 := u4x1 h.g2.c164 (neg2 b9) (neg2 b53) (neg2 b55)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b619 : ¬ v 619 := u3x0 h.g39.c3512 (neg2 b376) b50
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  exact u5x5 (d8959 v h) b51 b619 (neg2 b104) (neg2 b61) (neg2 b287)

theorem d11457 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 542 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b358 : v 358 := u6x0 (d11451 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b104 : v 104 := u2x1 h.g21.c1924 (neg2 b358)
  have b6 : v 6 := u6x0 (d11427 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b5 : v 5 := u6x0 (d11420 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b3 : ¬ v 3 := u7x0 (d11454 v h) b35 (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b571 : ¬ v 571 := u2x0 (d8450 v h) b3
  have b69 : v 69 := u4x3 (d10472 v h) b3 (neg2 b72) b68
  have b276 : ¬ v 276 := u3x0 h.g15.c1299 (neg2 b72) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b347 : ¬ v 347 := u14x0 (d11456 v h) (neg2 b38) b243 (neg2 b173) (neg2 b92) (neg2 b69) (neg2 b104) (neg2 b6) (neg2 b5) (neg2 b542) b142 (neg2 b287) (neg2 b376) (neg2 b575)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b22 : ¬ v 22 := u9x0 (d11403 v h) (neg2 b19) (neg2 b6) b243 (neg2 b92) b108 b258 (neg2 b353) (neg2 b575)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b329 : ¬ v 329 := u3x1 h.g31.c2696 (neg2 b542) b2
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b418 : ¬ v 418 := u2x0 h.g25.c2205 b329
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b12 : v 12 := u8x0 (d11404 v h) (neg2 b64) b571 b411 b4 (neg2 b92) b414 (neg2 b353)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b275 : v 275 := u2x1 h.g23.c2056 (neg2 b374)
  have b417 : ¬ v 417 := u2x0 h.g25.c2203 (neg2 b275)
  have b280 : v 280 := u7x2 (d10008 v h) (neg2 b84) b1 b277 b276 b279 (neg2 b275)
  have b60 : v 60 := u4x0 (d9728 v h) b3 b418 b417
  have b33 : v 33 := u3x2 h.g15.c1331 (neg2 b280) (neg2 b102)
  have b34 : v 34 := u3x2 h.g29.c2554 (neg2 b508) (neg2 b60)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11458 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 3 ∨ ¬ v 92 ∨ ¬ v 38 ∨ ¬ v 35 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 353 ∨ v 212 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b217 : ¬ v 217 := u2x0 h.g12.c1077 b12
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b208 : v 208 := u11x2 (d11428 v h) (neg2 b35) b217 (neg2 b38) (neg2 b92) (neg2 b173) (neg2 b6) (neg2 b5) (neg2 b353) b212 (neg2 b575)
  have b8 : v 8 := u3x2 h.g12.c1045 (neg2 b208) (neg2 b92)
  have b20 : v 20 := u3x2 h.g12.c1046 (neg2 b208) (neg2 b93)
  exact u4x4 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17) (neg2 b20)

theorem d11460 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 3 ∨ v 253 ∨ v 252 ∨ v 124 ∨ ¬ v 53 ∨ ¬ v 35 ∨ v 134 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 247 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b91 : v 91 := u8x6 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b35) (neg2 b3) b134 b124 (neg2 b575)
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  exact u2x2 h.g13.c1207 (neg2 b249) b15

theorem d11461 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b619 : v 619 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b49 : v 49 := u2x1 (d8447 v h) (neg2 b619)
  have b50 : v 50 := u3x2 h.g39.c3512 (neg2 b619) (neg2 b376)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d11462 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 377 ∨ ¬ v 620 ∨ v 390 ∨ ¬ v 104 ∨ v 389 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b620 : v 620 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u4x2 (d10404 v h) (neg2 b66) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b276 : ¬ v 276 := u2x0 h.g15.c1297 (neg2 b66)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b280 : ¬ v 280 := u3x0 h.g15.c1332 (neg2 b104) b49
  have b59 : ¬ v 59 := u3x1 h.g39.c3520 (neg2 b620) b49
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b50) (neg2 b53)
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b50) (neg2 b54)
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b375 : v 375 := u5x3 (d10307 v h) (neg2 b376) b2 b374 b373
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b323 : v 323 := u2x1 h.g23.c2064 (neg2 b375)
  have b16 : ¬ v 16 := u4x1 h.g2.c186 (neg2 b6) (neg2 b19) (neg2 b24)
  have b15 : ¬ v 15 := u4x1 h.g0.c46 (neg2 b5) (neg2 b19) (neg2 b24)
  have b542 : ¬ v 542 := u3x0 h.g31.c2695 (neg2 b323) b1
  have b414 : ¬ v 414 := u3x0 h.g25.c2191 (neg2 b323) b3
  have b413 : v 413 := u5x3 (d10421 v h) (neg2 b66) b16 b414 b411
  have b540 : ¬ v 540 := u3x0 h.g31.c2685 (neg2 b66) b15
  have b281 : ¬ v 281 := u6x0 (d10130 v h) b2 b542 b540 b539 (neg2 b84)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d11463 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 285 ∨ v 3 ∨ v 60 ∨ v 286 ∨ ¬ v 84 ∨ ¬ v 19 ∨ ¬ v 377 ∨ ¬ v 620 ∨ v 390 ∨ v 389 ∨ ¬ v 18 ∨ v 283 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : ¬ v 49 := fun z => rejected (Or.inl z)
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b620 : v 620 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b390 : ¬ v 390 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b389 : ¬ v 389 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b283 : ¬ v 283 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b282 : ¬ v 282 := u2x0 h.g15.c1342 (neg2 b66)
  have b418 : ¬ v 418 := u2x0 h.g25.c2207 b49
  have b59 : ¬ v 59 := u3x1 h.g39.c3520 (neg2 b620) b49
  have b417 : v 417 := u4x3 (d9728 v h) b60 b3 b418
  have b5 : v 5 := u5x3 (d9716 v h) b59 (neg2 b377) b390 b389
  have b281 : v 281 := u2x1 h.g25.c2202 (neg2 b417)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  exact u7x7 (d10017 v h) (neg2 b84) b2 (neg2 b281) b286 b283 b282 b285

theorem d11464 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 21 ∨ v 285 ∨ v 333 ∨ v 279 ∨ ¬ v 138 ∨ v 411 ∨ v 60 ∨ v 286 ∨ v 386 ∨ ¬ v 84 ∨ v 330 ∨ v 282 ∨ v 276 ∨ ¬ v 19 ∨ v 444 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b333 : ¬ v 333 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b279 : ¬ v 279 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b60 : ¬ v 60 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b286 : ¬ v 286 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b330 : ¬ v 330 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b276 : ¬ v 276 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b277 : ¬ v 277 := u2x0 h.g15.c1304 b82
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b445 : ¬ v 445 := u3x2 (d10449 v h) (neg2 b414) (neg2 b138)
  have b334 : v 334 := u7x2 (d10073 v h) (neg2 b84) b2 b331 (neg2 b329) b333 b330
  have b347 : ¬ v 347 := u5x1 (d10345 v h) b21 b445 b443 b444
  have b34 : v 34 := u3x2 h.g19.c1748 (neg2 b334) (neg2 b102)
  have b35 : ¬ v 35 := u4x3 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b34)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b280 : ¬ v 280 := u3x0 h.g15.c1331 (neg2 b102) b33
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b275 : ¬ v 275 := u7x6 (d10008 v h) (neg2 b84) b1 b280 b277 b276 b279
  have b59 : ¬ v 59 := u3x1 h.g29.c2553 (neg2 b508) b33
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  exact u5x5 (d9714 v h) b59 (neg2 b376) b385 b386 b2

theorem d11465 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : ¬ v 51 := fun z => rejected (Or.inl z)
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b390 : ¬ v 390 := u2x0 h.g23.c2092 b51
  have b422 : ¬ v 422 := u2x0 h.g25.c2218 b51
  have b61 : ¬ v 61 := u5x3 (d8959 v h) b51 b619 (neg2 b104) (neg2 b287)
  have b620 : v 620 := u5x3 (d10294 v h) b51 (neg2 b287) (neg2 b104) b619
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b276 : ¬ v 276 := u2x0 h.g15.c1297 (neg2 b66)
  have b282 : ¬ v 282 := u2x0 h.g15.c1342 (neg2 b66)
  have b330 : ¬ v 330 := u2x0 h.g19.c1714 (neg2 b66)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b69 : v 69 := u4x2 (d10404 v h) (neg2 b66) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b50 : ¬ v 50 := u8x0 (d11462 v h) (neg2 b377) (neg2 b620) b390 (neg2 b104) b389 (neg2 b376) (neg2 b575)
  have b386 : ¬ v 386 := u2x0 h.g23.c2081 b50
  have b286 : ¬ v 286 := u3x0 h.g15.c1377 (neg2 b104) b50
  have b60 : ¬ v 60 := u3x1 h.g39.c3521 (neg2 b620) b50
  have b6 : v 6 := u5x2 (d9904 v h) b60 (neg2 b377) b422 b421
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b55 : v 55 := u2x1 h.g10.c860 (neg2 b168)
  have b279 : ¬ v 279 := u3x0 h.g15.c1321 (neg2 b92) b3
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b49 : v 49 := u13x0 (d11463 v h) b285 b3 b60 b286 (neg2 b84) (neg2 b19) (neg2 b377) (neg2 b620) b390 b389 (neg2 b18) b283
  have b21 : ¬ v 21 := u4x1 h.g4.c396 (neg2 b17) (neg2 b49) (neg2 b53)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : ¬ v 5 := u19x0 (d11464 v h) b21 b285 b333 b279 (neg2 b138) b411 b60 b286 b386 (neg2 b84) b330 b282 b276 (neg2 b19) b444 (neg2 b287) (neg2 b376) (neg2 b575)
  have b542 : ¬ v 542 := u6x1 (d11420 v h) b5 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d11466 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 179 ∨ ¬ v 63 ∨ ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 84 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b179 : ¬ v 179 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b55 : v 55 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b542 : ¬ v 542 := u6x1 (d11420 v h) b5 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b178 : v 178 := u6x5 (d9832 v h) b79 (neg2 b57) b179 b177 b5
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b13 : v 13 := u2x1 h.g10.c928 (neg2 b178)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  exact u4x4 h.g2.c164 (neg2 b9) (neg2 b13) (neg2 b53) (neg2 b55)

theorem d11467 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b69 : v 69 := u5x3 (d10408 v h) b49 (neg2 b77) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b167 : ¬ v 167 := u2x0 h.g9.c855 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b55 : v 55 := u2x1 h.g10.c860 (neg2 b168)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b51) (neg2 b53)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b100 : ¬ v 100 := u5x0 (d10006 v h) b21 b243 b242 b241
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b179 : ¬ v 179 := u2x0 h.g10.c929 b100
  have b5 : v 5 := u9x0 (d11466 v h) b179 (neg2 b63) (neg2 b53) (neg2 b55) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b13 : ¬ v 13 := u4x1 h.g1.c157 (neg2 b5) (neg2 b51) (neg2 b55)
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  exact u2x2 h.g9.c790 (neg2 b143) b13

theorem d11468 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b49 : ¬ v 49 := u4x2 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b51)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b69 : v 69 := u5x3 (d10408 v h) b49 (neg2 b77) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b6 : ¬ v 6 := u6x0 (d11467 v h) (neg2 b19) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b542 : ¬ v 542 := u6x1 (d11427 v h) b6 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b137 : v 137 := u5x2 (d10394 v h) b50 (neg2 b77) b136 b138
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b22 : ¬ v 22 := u4x1 h.g4.c408 (neg2 b19) (neg2 b51) (neg2 b54)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b21 : ¬ v 21 := u4x1 h.g4.c407 (neg2 b19) (neg2 b51) (neg2 b53)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b35 : ¬ v 35 := u4x0 h.g6.c548 (neg2 b38) (neg2 b51) (neg2 b54)
  have b37 : ¬ v 37 := u4x0 h.g6.c555 (neg2 b38) (neg2 b53) (neg2 b54)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b365 : ¬ v 365 := u3x1 h.g23.c2071 (neg2 b375) b15
  have b614 : v 614 := u5x2 (d10273 v h) b35 (neg2 b287) b612 (neg2 b102)
  exact u2x2 h.g39.c3452 (neg2 b614) b365

theorem d11469 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 61 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b70 : ¬ v 70 := u2x0 (d9093 v h) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b69 : v 69 := u4x2 (d10402 v h) (neg2 b61) b68 b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11420 v h) b5 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  exact u6x6 (d10129 v h) b5 (neg2 b287) b542 b540 b539 (neg2 b84)

theorem d11470 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 567 ∨ v 19 ∨ ¬ v 137 ∨ v 543 ∨ v 11 ∨ ¬ v 85 ∨ v 568 ∨ v 109 ∨ v 243 ∨ ¬ v 305 ∨ ¬ v 69 ∨ ¬ v 61 ∨ v 134 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b567 : ¬ v 567 := fun z => rejected (Or.inr (Or.inl z))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b570 : ¬ v 570 := u3x0 h.g34.c2997 (neg2 b353) b11
  have b292 : v 292 := u7x2 (d10025 v h) b6 (neg2 b85) b291 b289 b288 (neg2 b287)
  have b91 : ¬ v 91 := u6x5 (d10184 v h) b11 (neg2 b305) b570 b567 b568
  exact u12x12 (d11412 v h) b243 b134 b124 b109 (neg2 b69) b354 (neg2 b292) b91 (neg2 b173) (neg2 b353) (neg2 b18) (neg2 b575)

theorem d11471 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ ¬ v 6 ∨ v 158 ∨ ¬ v 3 ∨ ¬ v 54 ∨ ¬ v 102 ∨ v 509 ∨ ¬ v 53 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b91 : ¬ v 91 := fun z => rejected (Or.inl z)
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b54 : v 54 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b35 : ¬ v 35 := u8x2 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b3) b134 b124 b91 (neg2 b575)
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b37 : ¬ v 37 := u4x0 h.g6.c555 (neg2 b38) (neg2 b53) (neg2 b54)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  exact u3x3 h.g39.c3457 (neg2 b614) (neg2 b347) b37

theorem d11472 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ ¬ v 167 ∨ v 379 ∨ v 568 ∨ v 243 ∨ v 509 ∨ ¬ v 53 ∨ ¬ v 305 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b568 : ¬ v 568 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b85 : v 85 := u2x1 h.g9.c855 (neg2 b167)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b521 : ¬ v 521 := u2x0 h.g30.c2603 (neg2 b287)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b19 : ¬ v 19 := u4x3 h.g0.c36 (neg2 b2) (neg2 b5) (neg2 b18)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b6 : v 6 := u17x0 (d11470 v h) b567 b19 (neg2 b137) b543 b11 (neg2 b85) b568 b109 b243 (neg2 b305) (neg2 b69) (neg2 b61) b134 (neg2 b287) (neg2 b18) (neg2 b575)
  have b91 : v 91 := u12x0 (d11471 v h) (neg2 b6) b158 (neg2 b3) (neg2 b54) (neg2 b102) b509 (neg2 b53) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b570 : v 570 := u6x2 (d10184 v h) b11 (neg2 b305) b567 b568 (neg2 b91)
  have b310 : v 310 := u6x2 (d10045 v h) b11 (neg2 b91) (neg2 b305) b307 b306
  have b347 : ¬ v 347 := u3x1 h.g34.c2996 (neg2 b570) b9
  have b38 : v 38 := u3x2 h.g17.c1557 (neg2 b310) (neg2 b102)
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b35 : ¬ v 35 := u4x0 h.g6.c548 (neg2 b38) (neg2 b51) (neg2 b54)
  exact u5x5 (d9983 v h) (neg2 b61) b379 b35 b522 b521

theorem d11473 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 379 ∨ ¬ v 63 ∨ v 243 ∨ v 509 ∨ ¬ v 53 ∨ ¬ v 305 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b167 : v 167 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b568 : ¬ v 568 := u3x0 h.g34.c2980 (neg2 b63) b9
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b85 : v 85 := u2x1 h.g9.c855 (neg2 b167)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b92 : v 92 := u14x0 (d11472 v h) (neg2 b167) b379 b568 b243 b509 (neg2 b53) (neg2 b305) (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b35 : ¬ v 35 := u12x6 (d11460 v h) (neg2 b51) (neg2 b3) b253 b252 b124 (neg2 b53) b134 (neg2 b6) (neg2 b5) b247 (neg2 b575)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b51) (neg2 b54)
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b574 : v 574 := u6x2 (d10192 v h) b12 (neg2 b305) b572 b571 (neg2 b92)
  exact u3x3 h.g34.c3037 (neg2 b574) (neg2 b347) b10

theorem d11474 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 63 ∨ v 243 ∨ ¬ v 53 ∨ ¬ v 305 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 5 ∨ v 443 ∨ ¬ v 61 ∨ ¬ v 51 ∨ v 134 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b50 : v 50 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b305 : v 305 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b134 : ¬ v 134 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b19 : ¬ v 19 := u4x1 h.g4.c400 (neg2 b18) (neg2 b50) (neg2 b51)
  have b2 : ¬ v 2 := u4x0 h.g1.c148 (neg2 b5) (neg2 b50) (neg2 b51)
  have b49 : ¬ v 49 := u4x2 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b50)
  have b21 : ¬ v 21 := u4x1 h.g4.c402 (neg2 b18) (neg2 b50) (neg2 b53)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b22 : ¬ v 22 := u4x1 h.g4.c403 (neg2 b18) (neg2 b50) (neg2 b54)
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b51) (neg2 b54)
  have b445 : ¬ v 445 := u3x0 h.g26.c2313 (neg2 b305) b22
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b3 : v 3 := u6x4 (d9784 v h) b58 (neg2 b72) b109 b108 b107
  have b35 : ¬ v 35 := u12x6 (d11460 v h) (neg2 b51) (neg2 b3) b253 b252 b124 (neg2 b53) b134 (neg2 b6) (neg2 b5) b247 (neg2 b575)
  have b340 : v 340 := u6x1 (d10077 v h) b90 b337 (neg2 b335) b339 b336
  exact u3x3 h.g20.c1793 (neg2 b340) (neg2 b102) b35

theorem d11475 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 63 ∨ v 243 ∨ ¬ v 53 ∨ v 540 ∨ v 542 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 5 ∨ ¬ v 51 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b168 : v 168 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b92 : v 92 := u2x1 h.g10.c858 (neg2 b168)
  have b55 : v 55 := u2x1 h.g10.c860 (neg2 b168)
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b13 : ¬ v 13 := u4x1 h.g1.c157 (neg2 b5) (neg2 b51) (neg2 b55)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b311 : ¬ v 311 := u6x1 (d10131 v h) b13 b542 b540 b539 (neg2 b84)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b144 : ¬ v 144 := u2x0 h.g9.c791 b99
  have b2 : v 2 := u6x4 (d9808 v h) b78 (neg2 b57) b144 b143 b142
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  have b375 : v 375 := u5x3 (d10302 v h) b13 (neg2 b381) b374 b373
  have b359 : v 359 := u2x1 h.g34.c3032 (neg2 b574)
  exact u3x3 h.g23.c2070 (neg2 b375) (neg2 b359) b13

theorem d11476 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 243 ∨ ¬ v 53 ∨ v 540 ∨ v 542 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inl z))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b50 : ¬ v 50 := u14x0 (d11474 v h) (neg2 b63) b243 (neg2 b53) (neg2 b305) (neg2 b69) (neg2 b84) (neg2 b5) b443 (neg2 b61) (neg2 b51) b134 (neg2 b18) (neg2 b575)
  have b168 : ¬ v 168 := u12x0 (d11475 v h) (neg2 b63) b243 (neg2 b53) b540 b542 (neg2 b69) (neg2 b84) (neg2 b5) (neg2 b51) (neg2 b376) (neg2 b575)
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  have b54 : v 54 := u2x1 h.g10.c857 (neg2 b167)
  have b379 : v 379 := u13x1 (d11473 v h) (neg2 b167) (neg2 b63) b243 b509 (neg2 b53) (neg2 b305) (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b11 : ¬ v 11 := u4x1 h.g1.c156 (neg2 b5) (neg2 b51) (neg2 b54)
  have b21 : v 21 := u3x2 h.g35.c3053 (neg2 b575) (neg2 b379)
  have b374 : ¬ v 374 := u3x0 h.g23.c2061 (neg2 b305) b11
  have b22 : ¬ v 22 := u4x1 h.g5.c415 (neg2 b21) (neg2 b53) (neg2 b54)
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b347 : ¬ v 347 := u3x1 h.g23.c2068 (neg2 b375) b9
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  exact u4x4 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51) (neg2 b54)

theorem d11477 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 517 ∨ v 513 ∨ ¬ v 53 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inl z))
  have b513 : ¬ v 513 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g35.c3053 (neg2 b575) (neg2 b379)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11478 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 540 ∨ v 542 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : v 53 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inl z))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b63 : v 63 := u6x0 (d11477 v h) b517 b513 (neg2 b53) (neg2 b376) (neg2 b575)
  have b243 : v 243 := u11x1 (d11476 v h) (neg2 b63) (neg2 b53) b540 b542 (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b173 : ¬ v 173 := u5x3 (d8977 v h) (neg2 b243) (neg2 b53) (neg2 b51) (neg2 b61)
  have b91 : ¬ v 91 := u3x1 h.g13.c1182 (neg2 b243) b9
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b54 : ¬ v 54 := u12x4 (d11471 v h) b91 (neg2 b6) b158 (neg2 b3) (neg2 b102) b509 (neg2 b53) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b49 : ¬ v 49 := u4x2 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b51)
  have b132 : ¬ v 132 := u2x0 h.g8.c719 b54
  exact u6x6 (d9804 v h) b58 (neg2 b77) b132 b133 b49 b134

theorem d11479 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 2 ∨ v 540 ∨ v 542 ∨ ¬ v 84 ∨ ¬ v 5 ∨ v 377 ∨ ¬ v 51 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b473 : ¬ v 473 := u2x0 h.g27.c2395 (neg2 b317)
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  exact u5x5 (d9951 v h) (neg2 b66) b377 b24 b473 b474

theorem d11480 (v : Nat → Prop) (h : Inputs v) : v 540 ∨ v 542 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : ¬ v 540 := fun z => rejected (Or.inl z)
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b53 : ¬ v 53 := u9x0 (d11478 v h) b540 b542 (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b430 : ¬ v 430 := u2x0 h.g25.c2240 b53
  have b243 : v 243 := u5x2 (d10002 v h) (neg2 b104) b53 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b286 : ¬ v 286 := u3x0 h.g15.c1377 (neg2 b104) b50
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b317 : ¬ v 317 := u10x0 (d11479 v h) (neg2 b2) b540 b542 (neg2 b84) (neg2 b5) b377 (neg2 b51) (neg2 b376) (neg2 b575)
  have b620 : v 620 := u4x2 (d10287 v h) b317 (neg2 b104) b619
  have b60 : ¬ v 60 := u3x1 h.g39.c3521 (neg2 b620) b50
  have b63 : ¬ v 63 := u3x1 h.g39.c3524 (neg2 b620) b53
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g35.c3053 (neg2 b575) (neg2 b379)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b429 : v 429 := u5x4 (d9912 v h) b60 (neg2 b379) b10 b430
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b281 : v 281 := u2x1 h.g25.c2235 (neg2 b429)
  exact u7x7 (d10015 v h) b4 (neg2 b85) (neg2 b281) b286 b283 b282 b285

theorem d11482 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 620 ∨ ¬ v 540 ∨ ¬ v 5 ∨ ¬ v 51 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b620 : v 620 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b53 : v 53 := u3x2 h.g39.c3524 (neg2 b620) (neg2 b63)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  exact u4x4 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51) (neg2 b53)

theorem d11483 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 ∨ ¬ v 3 ∨ ¬ v 2 ∨ ¬ v 540 ∨ ¬ v 69 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b620 : v 620 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b66 : v 66 := u2x1 h.g39.c3518 (neg2 b620)
  have b60 : ¬ v 60 := u3x1 h.g39.c3521 (neg2 b620) b50
  have b15 : v 15 := u3x2 h.g31.c2685 (neg2 b540) (neg2 b66)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b63 : ¬ v 63 := u5x0 (d11482 v h) (neg2 b620) (neg2 b540) (neg2 b5) (neg2 b51)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b21 : v 21 := u3x2 h.g35.c3053 (neg2 b575) (neg2 b379)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  have b37 : ¬ v 37 := u4x3 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b34)
  have b35 : ¬ v 35 := u4x3 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b102 : ¬ v 102 := u5x2 (d11437 v h) b35 (neg2 b61) b614 (neg2 b287)
  have b6 : v 6 := u3x2 h.g24.c2184 (neg2 b413) (neg2 b287)
  exact u8x8 (d6175 v h) b102 b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)

theorem d11484 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 10 ∨ v 9 ∨ ¬ v 379 ∨ v 413 ∨ ¬ v 137 ∨ v 373 ∨ ¬ v 69 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b375 : ¬ v 375 := u3x0 h.g23.c2068 (neg2 b347) b9
  have b414 : ¬ v 414 := u3x0 h.g25.c2194 (neg2 b347) b10
  have b374 : v 374 := u5x2 (d10306 v h) b9 (neg2 b379) b375 b373
  exact u5x5 (d10501 v h) b414 b413 (neg2 b374) (neg2 b69) (neg2 b137)

theorem d11485 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 317 ∨ v 59 ∨ ¬ v 540 ∨ ¬ v 5 ∨ ¬ v 51 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b59 : ¬ v 59 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b56 : ¬ v 56 := u4x3 h.g6.c550 (neg2 b35) (neg2 b40) (neg2 b51)
  have b15 : ¬ v 15 := u4x1 h.g1.c102 (neg2 b5) (neg2 b35) (neg2 b40)
  have b410 : ¬ v 410 := u2x0 h.g24.c2147 b56
  have b66 : ¬ v 66 := u3x1 h.g31.c2685 (neg2 b540) b15
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  exact u2x2 h.g37.c3247 b382 b66

theorem d11486 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 137 ∨ v 50 ∨ ¬ v 540 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 51 ∨ ¬ v 104 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  have b38 : v 38 := u3x2 h.g29.c2557 (neg2 b508) (neg2 b64)
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b173 : ¬ v 173 := u6x3 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b69) (neg2 b9)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b243 : v 243 := u5x2 (d10002 v h) (neg2 b104) b53 b242 b241
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b92 : ¬ v 92 := u3x1 h.g13.c1183 (neg2 b243) b10
  exact u2x2 h.g10.c858 (neg2 b168) b92

theorem d11487 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 413 ∨ v 237 ∨ ¬ v 137 ∨ v 373 ∨ ¬ v 540 ∨ ¬ v 69 ∨ ¬ v 5 ∨ ¬ v 51 ∨ v 239 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b375 : ¬ v 375 := u5x2 (d10500 v h) b414 b413 (neg2 b137) (neg2 b69)
  have b374 : ¬ v 374 := u5x2 (d10501 v h) b414 b413 (neg2 b69) (neg2 b137)
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b55 : ¬ v 55 := u4x3 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51)
  have b238 : ¬ v 238 := u2x0 h.g13.c1136 b55
  have b52 : v 52 := u6x2 (d9876 v h) b80 (neg2 b77) b238 b237 b239
  have b7 : ¬ v 7 := u4x1 h.g1.c154 (neg2 b5) (neg2 b51) (neg2 b52)
  have b62 : ¬ v 62 := u3x1 h.g31.c2682 (neg2 b540) b7
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  exact u2x2 h.g27.c2401 b378 b62

theorem d11488 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 2 ∨ ¬ v 540 ∨ ¬ v 69 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b239 : ¬ v 239 := u2x0 h.g13.c1138 (neg2 b104)
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b620 : ¬ v 620 := u9x0 (d11483 v h) (neg2 b3) (neg2 b2) (neg2 b540) (neg2 b69) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b317 : v 317 := u4x0 (d10287 v h) (neg2 b104) b620 b619
  have b281 : ¬ v 281 := u5x0 (d10291 v h) b50 (neg2 b104) b620 b619
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b509 : ¬ v 509 := u7x0 (d11485 v h) (neg2 b317) b59 (neg2 b540) (neg2 b5) (neg2 b51) (neg2 b287)
  have b508 : ¬ v 508 := u10x0 (d11486 v h) (neg2 b137) b50 (neg2 b540) (neg2 b69) (neg2 b5) (neg2 b61) (neg2 b51) (neg2 b104) (neg2 b575)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b414 : v 414 := u11x0 (d11487 v h) b413 b237 (neg2 b137) b373 (neg2 b540) (neg2 b69) (neg2 b5) (neg2 b51) b239 (neg2 b575)
  have b10 : v 10 := u3x2 h.g25.c2194 (neg2 b414) (neg2 b347)
  have b21 : ¬ v 21 := u4x3 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b9 : v 9 := u3x2 h.g31.c2683 (neg2 b540) (neg2 b63)
  have b173 : ¬ v 173 := u6x3 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b69) (neg2 b9)
  have b6 : ¬ v 6 := u4x2 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b10)
  exact u3x3 (d9424 v h) b6 b173 (neg2 b137)

theorem d11489 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 540 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b300 : ¬ v 300 := u2x0 h.g17.c1472 (neg2 b61)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b137 : ¬ v 137 := u8x0 (d11488 v h) (neg2 b2) (neg2 b540) (neg2 b69) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b97 : ¬ v 97 := u3x1 h.g9.c773 (neg2 b138) b50
  have b9 : ¬ v 9 := u6x5 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b173) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b303 : ¬ v 303 := u3x0 h.g17.c1501 (neg2 b92) b10
  have b21 : v 21 := u3x2 h.g35.c3053 (neg2 b575) (neg2 b379)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b35 : v 35 := u5x0 (d11437 v h) (neg2 b61) (neg2 b102) b614 (neg2 b287)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b37 : ¬ v 37 := u4x1 h.g6.c547 (neg2 b35) (neg2 b51) (neg2 b53)
  have b517 : v 517 := u5x3 (d9976 v h) b63 (neg2 b376) b34 b518
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b299 : v 299 := u2x1 h.g29.c2591 (neg2 b517)
  exact u7x7 (d10036 v h) b9 (neg2 b84) (neg2 b299) b301 b300 b303 b304

theorem d11490 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b2 : ¬ v 2 := u8x0 (d11489 v h) (neg2 b540) (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b133 : ¬ v 133 := u2x0 h.g8.c720 b91
  have b9 : ¬ v 9 := u6x5 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b173) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b21 : v 21 := u3x2 h.g35.c3053 (neg2 b575) (neg2 b379)
  have b50 : ¬ v 50 := u4x2 h.g4.c402 (neg2 b18) (neg2 b21) (neg2 b53)
  have b49 : ¬ v 49 := u4x2 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b53)
  have b97 : ¬ v 97 := u3x1 h.g9.c773 (neg2 b138) b50
  have b90 : ¬ v 90 := u3x1 h.g7.c628 (neg2 b69) b49
  have b132 : v 132 := u6x2 (d9804 v h) b58 (neg2 b77) b133 b49 b134
  have b369 : ¬ v 369 := u2x0 h.g22.c2008 b97
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b54 : v 54 := u2x1 h.g8.c719 (neg2 b132)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b12 : ¬ v 12 := u4x1 h.g3.c296 (neg2 b6) (neg2 b51) (neg2 b54)
  have b35 : v 35 := u5x0 (d11437 v h) (neg2 b61) (neg2 b102) b614 (neg2 b287)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b3 : ¬ v 3 := u8x3 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b35) b134 b124 b91 (neg2 b575)
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d11491 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 35 ∨ ¬ v 358 ∨ ¬ v 6 ∨ ¬ v 353 ∨ ¬ v 69 ∨ v 212 ∨ ¬ v 5 ∨ ¬ v 51 ∨ ¬ v 104 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b358 : v 358 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b108 : ¬ v 108 := u2x0 h.g7.c651 (neg2 b92)
  have b9 : ¬ v 9 := u6x5 (d8252 v h) (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b173) (neg2 b69)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b98 : ¬ v 98 := u5x0 (d10004 v h) b9 b243 b242 b241
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b3 : ¬ v 3 := u10x1 (d11458 v h) (neg2 b173) (neg2 b92) (neg2 b38) (neg2 b35) (neg2 b6) (neg2 b5) (neg2 b353) b212 (neg2 b575)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  exact u6x6 (d9784 v h) b58 (neg2 b72) b109 b108 b3 b107

theorem d11493 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 9 ∨ ¬ v 3 ∨ v 252 ∨ v 88 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 247 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b21 : v 21 := u13x2 (d9005 v h) b102 b81 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b10 : v 10 := u8x5 (d6175 v h) b102 b88 b81 (neg2 b61) (neg2 b6) b9 (neg2 b5)
  exact u4x4 h.g2.c172 (neg2 b3) (neg2 b10) (neg2 b17) (neg2 b21)

theorem d11494 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 3 ∨ v 252 ∨ v 88 ∨ ¬ v 2 ∨ ¬ v 35 ∨ ¬ v 358 ∨ ¬ v 6 ∨ v 247 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 51 ∨ ¬ v 104 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b358 : v 358 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b169 : ¬ v 169 := u2x0 h.g10.c862 (neg2 b104)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b102 : v 102 := u12x0 (d11493 v h) b9 (neg2 b3) b252 b88 (neg2 b2) (neg2 b6) b247 (neg2 b5) (neg2 b61) (neg2 b18) (neg2 b575)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b38 : v 38 := u3x2 h.g22.c1929 (neg2 b358) (neg2 b102)
  have b91 : v 91 := u8x6 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b35) (neg2 b3) b134 b124 (neg2 b575)
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b243 : ¬ v 243 := u3x0 h.g13.c1182 (neg2 b91) b9
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b168 : v 168 := u6x2 (d9828 v h) b78 (neg2 b77) b169 b167 b50
  have b253 : v 253 := u12x2 (d11460 v h) (neg2 b51) (neg2 b3) b252 b124 (neg2 b53) (neg2 b35) b134 (neg2 b6) (neg2 b5) b247 (neg2 b575)
  have b92 : v 92 := u2x1 h.g10.c858 (neg2 b168)
  exact u2x2 h.g14.c1217 (neg2 b253) (neg2 b92)

theorem d11495 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b134 : ¬ v 134 := u2x0 h.g8.c724 (neg2 b104)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b540 : ¬ v 540 := u7x0 (d11490 v h) (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b542 : v 542 := u8x1 (d11480 v h) b540 (neg2 b69) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b6 : v 6 := u6x0 (d11427 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : v 358 := u6x0 (d11451 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b35 : v 35 := u6x0 (d11457 v h) (neg2 b542) (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b138 : ¬ v 138 := u11x0 (d11491 v h) (neg2 b35) (neg2 b358) (neg2 b6) (neg2 b353) (neg2 b69) b212 (neg2 b5) (neg2 b51) (neg2 b104) (neg2 b575)
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b9 : v 9 := u15x0 (d11494 v h) (neg2 b3) b252 b88 (neg2 b2) (neg2 b35) (neg2 b358) (neg2 b6) b247 (neg2 b5) (neg2 b61) (neg2 b51) (neg2 b104) (neg2 b18) (neg2 b575)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b243 : v 243 := u5x2 (d10002 v h) (neg2 b104) b53 b242 b241
  have b102 : v 102 := u13x0 (d9005 v h) b81 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b91 : v 91 := u8x6 (d11409 v h) (neg2 b6) (neg2 b51) (neg2 b35) (neg2 b3) b134 b124 (neg2 b575)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  exact u3x3 h.g12.c1044 (neg2 b208) (neg2 b91) b7

theorem d11496 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b69 : ¬ v 69 := u6x0 (d11495 v h) (neg2 b84) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d9092 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b317 : ¬ v 317 := u2x1 h.g27.c2395 (neg2 b473)
  have b54 : ¬ v 54 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b51)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b620 : v 620 := u4x2 (d10287 v h) b317 (neg2 b104) b619
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b64 : ¬ v 64 := u3x1 h.g39.c3525 (neg2 b620) b54
  exact u2x2 h.g30.c2653 b380 b64

theorem d11497 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 10 ∨ v 253 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 3 ∨ ¬ v 5 ∨ v 377 ∨ ¬ v 51 ∨ ¬ v 104 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b56 : ¬ v 56 := u4x3 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b51)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b12 : v 12 := u2x1 h.g14.c1215 (neg2 b252)
  have b317 : ¬ v 317 := u2x1 h.g27.c2395 (neg2 b473)
  have b54 : ¬ v 54 := u4x3 h.g3.c296 (neg2 b6) (neg2 b12) (neg2 b51)
  have b22 : ¬ v 22 := u4x3 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17)
  have b620 : v 620 := u4x2 (d10287 v h) b317 (neg2 b104) b619
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b64 : ¬ v 64 := u3x1 h.g39.c3525 (neg2 b620) b54
  exact u2x2 h.g30.c2653 b380 b64

theorem d11498 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b51 : v 51 := u5x0 (d11465 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u5x0 (d11468 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : ¬ v 84 := u5x0 (d11496 v h) (neg2 b104) (neg2 b287) (neg2 b376) (neg2 b575)
  have b69 : ¬ v 69 := u2x0 h.g7.c622 b84
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d9092 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b339 : ¬ v 339 := u2x1 (d9102 v h) (neg2 b70)
  have b291 : ¬ v 291 := u2x1 (d9103 v h) (neg2 b70)
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b53 : v 53 := u5x1 (d10002 v h) (neg2 b104) b243 b242 b241
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b10 : ¬ v 10 := u4x1 h.g3.c295 (neg2 b6) (neg2 b51) (neg2 b53)
  have b15 : ¬ v 15 := u12x0 (d11497 v h) b10 b253 (neg2 b2) (neg2 b6) (neg2 b3) (neg2 b5) b377 (neg2 b51) (neg2 b104) (neg2 b376) (neg2 b575)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b247 : v 247 := u6x5 (d9880 v h) b81 (neg2 b57) b248 b249 b9
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b22 : ¬ v 22 := u4x3 h.g0.c39 (neg2 b2) (neg2 b11) (neg2 b18)
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b208 : ¬ v 208 := u4x0 (d8405 v h) b69 (neg2 b64) b68
  have b444 : ¬ v 444 := u3x0 h.g26.c2305 (neg2 b64) b22
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b52 : v 52 := u5x0 (d10315 v h) (neg2 b104) b208 b207 b206
  have b35 : v 35 := u11x7 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b336 b288 b444
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d11500 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 91 ∨ ¬ v 5 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  exact u5x5 (d4767 v h) (neg2 b138) (neg2 b5) (neg2 b91) (neg2 b27) (neg2 b94)

theorem d11501 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 10 ∨ v 9 ∨ v 253 ∨ v 248 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b247 : ¬ v 247 := u2x0 h.g13.c1201 b11
  have b252 : ¬ v 252 := u2x0 h.g14.c1215 b12
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11502 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ v 257 ∨ v 222 ∨ v 303 ∨ v 10 ∨ ¬ v 27 ∨ v 351 ∨ v 208 ∨ ¬ v 102 ∨ v 253 ∨ v 258 ∨ v 223 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 207 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inl z))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b303 : ¬ v 303 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b32 : ¬ v 32 := u4x3 h.g0.c74 (neg2 b5) (neg2 b15) (neg2 b27)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b252 : v 252 := u6x4 (d9884 v h) b81 (neg2 b72) b254 b10 b253
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b476 : ¬ v 476 := u3x0 h.g28.c2433 (neg2 b66) b32
  have b88 : v 88 := u2x1 h.g14.c1213 (neg2 b252)
  have b508 : v 508 := u10x4 (d11219 v h) b37 (neg2 b88) b351 b303 (neg2 b102) b301 b349 b507 (neg2 b61)
  exact u6x6 (d10511 v h) b476 b475 (neg2 b508) b208 b207 b206

theorem d11503 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ v 351 ∨ ¬ v 29 ∨ v 208 ∨ v 443 ∨ ¬ v 102 ∨ v 253 ∨ v 258 ∨ v 223 ∨ v 291 ∨ v 339 ∨ ¬ v 2 ∨ ¬ v 6 ∨ v 207 ∨ ¬ v 91 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 3 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b351 : ¬ v 351 := fun z => rejected (Or.inr (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b208 : ¬ v 208 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b253 : ¬ v 253 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b91 : v 91 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b248 : ¬ v 248 := u2x0 h.g13.c1203 (neg2 b91)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b10 : ¬ v 10 := u4x1 h.g2.c211 (neg2 b6) (neg2 b27) (neg2 b29)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b303 : ¬ v 303 := u3x0 h.g17.c1500 (neg2 b91) b9
  have b22 : ¬ v 22 := u11x0 (d11501 v h) b10 b9 b253 b248 (neg2 b2) (neg2 b6) (neg2 b5) (neg2 b3) (neg2 b18) (neg2 b575)
  have b222 : ¬ v 222 := u2x0 h.g12.c1091 b22
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b444 : ¬ v 444 := u3x0 h.g26.c2305 (neg2 b64) b22
  have b15 : ¬ v 15 := u19x0 (d11502 v h) b257 b222 b303 b10 (neg2 b27) b351 b208 (neg2 b102) b253 b258 b223 (neg2 b2) (neg2 b6) b207 (neg2 b5) (neg2 b61) (neg2 b376) (neg2 b575)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b247 : v 247 := u6x5 (d9880 v h) b81 (neg2 b57) b248 b249 b9
  have b11 : v 11 := u2x1 h.g13.c1201 (neg2 b247)
  have b88 : v 88 := u2x1 h.g13.c1199 (neg2 b247)
  have b30 : ¬ v 30 := u4x3 h.g0.c72 (neg2 b5) (neg2 b11) (neg2 b27)
  have b35 : v 35 := u11x7 (d6238 v h) (neg2 b88) (neg2 b102) b339 b291 b289 b337 b443 b336 b288 b444
  have b476 : ¬ v 476 := u3x0 h.g28.c2431 (neg2 b64) b30
  have b37 : ¬ v 37 := u4x3 h.g5.c435 (neg2 b27) (neg2 b29) (neg2 b35)
  have b508 : ¬ v 508 := u6x2 (d10511 v h) b476 b475 b208 b207 b206
  exact u10x10 (d11219 v h) b37 (neg2 b88) b351 b303 b508 (neg2 b102) b301 b349 b507 (neg2 b61)

theorem d11504 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 87 ∨ v 223 ∨ v 213 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b87 : ¬ v 87 := fun z => rejected (Or.inr (Or.inl z))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b212 : ¬ v 212 := u2x0 h.g12.c1061 b87
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d11505 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ ¬ v 101 ∨ ¬ v 36 ∨ v 218 ∨ v 223 ∨ v 213 ∨ v 291 ∨ ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 5 ∨ v 288 ∨ ¬ v 3 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b27 : ¬ v 27 := fun z => rejected (Or.inl z)
  have b101 : v 101 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b218 : ¬ v 218 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b223 : ¬ v 223 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b292 : ¬ v 292 := u3x0 h.g16.c1420 (neg2 b101) b27
  have b87 : ¬ v 87 := u7x0 (d10022 v h) b27 b292 b291 b289 b288 (neg2 b287)
  have b217 : ¬ v 217 := u2x0 h.g12.c1075 b87
  have b16 : ¬ v 16 := u10x0 (d11504 v h) b87 b223 b213 (neg2 b2) (neg2 b6) (neg2 b5) (neg2 b3) (neg2 b18) (neg2 b575)
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  exact u9x9 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)

theorem d11506 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 69 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : ¬ v 69 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b70 : v 70 := u4x3 (d10402 v h) (neg2 b61) b68 b69
  have b91 : v 91 := u2x1 h.g7.c629 (neg2 b70)
  have b207 : ¬ v 207 := u2x1 h.g40.c3647 (neg2 b70)
  have b173 : v 173 := u2x1 (d9090 v h) (neg2 b70)
  have b138 : v 138 := u2x1 (d9091 v h) (neg2 b70)
  have b6 : v 6 := u2x1 (d9092 v h) (neg2 b70)
  have b2 : v 2 := u2x1 (d9096 v h) (neg2 b70)
  have b19 : ¬ v 19 := u2x1 (d9098 v h) (neg2 b70)
  have b339 : ¬ v 339 := u2x1 (d9102 v h) (neg2 b70)
  have b291 : ¬ v 291 := u2x1 (d9103 v h) (neg2 b70)
  have b213 : ¬ v 213 := u2x0 h.g12.c1065 (neg2 b91)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b377 : ¬ v 377 := u3x1 h.g34.c3051 (neg2 b575) b19
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b218 : ¬ v 218 := u2x0 h.g12.c1079 (neg2 b92)
  have b253 : ¬ v 253 := u2x0 h.g14.c1217 (neg2 b92)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b94 : ¬ v 94 := u5x0 (d11500 v h) (neg2 b138) (neg2 b173) (neg2 b91) (neg2 b5)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b29 : v 29 := u4x2 (d10535 v h) b208 (neg2 b138) b207
  have b27 : v 27 := u15x0 (d11505 v h) (neg2 b101) (neg2 b36) b218 b223 b213 b291 (neg2 b2) (neg2 b6) (neg2 b5) b288 (neg2 b3) (neg2 b287) (neg2 b18) (neg2 b575)
  have b9 : ¬ v 9 := u4x1 h.g0.c71 (neg2 b5) (neg2 b27) (neg2 b29)
  have b351 : v 351 := u20x1 (d11503 v h) (neg2 b27) (neg2 b29) b208 b443 (neg2 b102) b253 b258 b223 b291 b339 (neg2 b2) (neg2 b6) b207 (neg2 b91) (neg2 b5) (neg2 b61) (neg2 b3) (neg2 b376) (neg2 b575)
  exact u3x3 h.g21.c1872 (neg2 b351) (neg2 b91) b9

theorem d11507 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b69 : ¬ v 69 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b421 : ¬ v 421 := u2x0 h.g25.c2214 (neg2 b287)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : v 3 := u4x0 (d10472 v h) (neg2 b72) b68 b69
  have b61 : ¬ v 61 := u5x0 (d11506 v h) b69 (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b70 : ¬ v 70 := u2x0 (d9098 v h) (neg2 b19)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b60 : ¬ v 60 := u4x0 (d10398 v h) b68 b69 b70
  have b49 : v 49 := u5x0 (d10408 v h) (neg2 b77) b68 b69 b70
  have b422 : v 422 := u5x3 (d9904 v h) b60 (neg2 b377) b6 b421
  have b51 : ¬ v 51 := u4x3 h.g4.c394 (neg2 b17) (neg2 b19) (neg2 b49)
  exact u2x2 h.g25.c2218 (neg2 b422) b51

theorem d11508 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 333 ∨ ¬ v 173 ∨ ¬ v 19 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b333 : v 333 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b42 : v 42 := u3x2 h.g19.c1742 (neg2 b333) (neg2 b96)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d11509 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ ¬ v 377 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b288 : ¬ v 288 := u3x0 h.g16.c1389 (neg2 b72) b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b2 : v 2 := u4x0 (d11432 v h) b138 (neg2 b84) b136
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b374 : ¬ v 374 := u3x0 h.g23.c2058 (neg2 b287) b5
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b330 : ¬ v 330 := u2x0 h.g19.c1712 (neg2 b64)
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b390 : v 390 := u5x2 (d9716 v h) b59 (neg2 b377) b5 b389
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b375 : v 375 := u5x3 (d10304 v h) b5 (neg2 b377) b374 b373
  have b51 : v 51 := u2x1 h.g23.c2092 (neg2 b390)
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b414 : v 414 := u5x0 (d10500 v h) b413 (neg2 b375) (neg2 b137) (neg2 b69)
  have b50 : ¬ v 50 := u4x2 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b51)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b333 : v 333 := u7x5 (d10071 v h) b4 (neg2 b85) b334 b331 (neg2 b329) b330
  have b96 : ¬ v 96 := u5x0 (d11508 v h) (neg2 b333) (neg2 b173) (neg2 b19) (neg2 b18)
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  have b99 : ¬ v 99 := u3x1 h.g16.c1418 (neg2 b292) b6
  have b35 : v 35 := u4x0 (d11424 v h) (neg2 b292) (neg2 b173) b81
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d11510 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 377 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b6 : v 6 := u5x0 (d11509 v h) (neg2 b377) (neg2 b287) (neg2 b376) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b324 : ¬ v 324 := u3x0 h.g19.c1671 (neg2 b72) b3
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b389 : ¬ v 389 := u2x0 h.g23.c2088 (neg2 b287)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b390 : ¬ v 390 := u2x0 h.g23.c2090 b323
  exact u5x5 (d9716 v h) b59 (neg2 b377) b390 b5 b389

theorem d11511 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 291 ∨ ¬ v 377 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b291 : ¬ v 291 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b6 : v 6 := u5x0 (d11509 v h) (neg2 b377) (neg2 b287) (neg2 b376) (neg2 b575)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b2 : ¬ v 2 := u5x0 (d11510 v h) (neg2 b377) (neg2 b287) (neg2 b376) (neg2 b575)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b288 : ¬ v 288 := u3x0 h.g16.c1388 (neg2 b57) b5
  have b540 : v 540 := u6x3 (d10129 v h) b5 (neg2 b287) b542 b539 (neg2 b84)
  have b292 : v 292 := u7x2 (d10023 v h) b5 (neg2 b84) b291 b289 b288 (neg2 b287)
  have b60 : ¬ v 60 := u3x1 h.g31.c2680 (neg2 b540) b2
  have b35 : v 35 := u4x0 (d11424 v h) (neg2 b292) (neg2 b173) b81
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b34 : ¬ v 34 := u4x2 h.g4.c344 (neg2 b18) (neg2 b19) (neg2 b35)
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  exact u7x7 (d10017 v h) (neg2 b84) b2 (neg2 b281) b286 b283 b282 b285

theorem d11512 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 386 ∨ v 1 ∨ v 414 ∨ v 2 ∨ v 411 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b386 : ¬ v 386 := fun z => rejected (Or.inr (Or.inl z))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u3x1 h.g31.c2680 (neg2 b540) b2
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b413 : v 413 := u4x2 (d10417 v h) b60 b414 b411
  have b385 : v 385 := u5x2 (d9714 v h) b59 (neg2 b376) b386 b2
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u2x2 h.g23.c2077 (neg2 b385) (neg2 b281)

theorem d11513 (v : Nat → Prop) (h : Inputs v) : v 1 ∨ v 414 ∨ v 2 ∨ v 327 ∨ v 324 ∨ v 3 ∨ v 542 ∨ ¬ v 84 ∨ v 328 ∨ v 539 ∨ ¬ v 376 ∨ v 325 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : ¬ v 1 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b327 : ¬ v 327 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b540 : ¬ v 540 := u7x0 (d11512 v h) b386 b1 b414 b2 b411 (neg2 b376)
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b281 : ¬ v 281 := u6x0 (d10130 v h) b2 b542 b540 b539 (neg2 b84)
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b59 : v 59 := u5x0 (d9714 v h) (neg2 b376) b385 b386 b2
  exact u4x4 (d10474 v h) (neg2 b59) b3 b414 b413

theorem d11514 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b6 : v 6 := u5x0 (d11509 v h) (neg2 b377) (neg2 b287) (neg2 b376) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b324 : ¬ v 324 := u3x0 h.g19.c1671 (neg2 b72) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b2 : ¬ v 2 := u5x0 (d11510 v h) (neg2 b377) (neg2 b287) (neg2 b376) (neg2 b575)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b1 : v 1 := u12x0 (d11513 v h) b414 b2 b327 b324 b3 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  have b5 : ¬ v 5 := u4x1 h.g0.c30 (neg2 b1) (neg2 b17) (neg2 b19)
  have b291 : v 291 := u6x1 (d11511 v h) b5 (neg2 b377) (neg2 b287) (neg2 b376) (neg2 b575)
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b42 : v 42 := u3x2 h.g9.c772 (neg2 b138) (neg2 b96)
  have b43 : v 43 := u3x2 h.g10.c910 (neg2 b173) (neg2 b96)
  exact u4x4 h.g4.c372 (neg2 b18) (neg2 b19) (neg2 b42) (neg2 b43)

theorem d11515 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b1 : ¬ v 1 := u4x0 h.g0.c30 (neg2 b5) (neg2 b17) (neg2 b19)
  have b2 : ¬ v 2 := u4x0 h.g0.c36 (neg2 b5) (neg2 b18) (neg2 b19)
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b4 : ¬ v 4 := u4x0 h.g2.c176 (neg2 b6) (neg2 b18) (neg2 b19)
  have b333 : ¬ v 333 := u3x0 h.g19.c1738 (neg2 b92) b4
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : v 414 := u12x1 (d11513 v h) b1 b2 b327 b324 b3 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  exact u2x2 h.g24.c2190 (neg2 b414) b329

theorem d11516 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 6 ∨ ¬ v 138 := by
  apply Classical.byContradiction
  intro rejected
  have b333 : v 333 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b97 : v 97 := u2x1 h.g19.c1736 (neg2 b333)
  have b4 : v 4 := u3x2 h.g19.c1738 (neg2 b333) (neg2 b92)
  have b50 : v 50 := u3x2 h.g9.c773 (neg2 b138) (neg2 b97)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  exact u4x4 h.g3.c288 (neg2 b4) (neg2 b6) (neg2 b50) (neg2 b51)

theorem d11517 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 1 ∨ v 157 ∨ v 3 ∨ ¬ v 4 ∨ v 159 ∨ v 124 ∨ v 123 ∨ v 108 ∨ ¬ v 6 ∨ v 2 ∨ ¬ v 5 ∨ v 142 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b157 : ¬ v 157 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : ¬ v 3 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b108 : ¬ v 108 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b142 : ¬ v 142 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g2.c232 (neg2 b4) (neg2 b6) (neg2 b35)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b39 : v 39 := u2x1 h.g9.c832 (neg2 b158)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b13 : ¬ v 13 := u4x1 h.g1.c101 (neg2 b5) (neg2 b35) (neg2 b39)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b143 : ¬ v 143 := u2x0 h.g9.c790 b13
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b144 : v 144 := u6x2 (d9808 v h) b78 (neg2 b57) b143 b2 b142
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  exact u2x2 h.g9.c792 (neg2 b144) (neg2 b98)

theorem d11518 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ v 2 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b4 : v 4 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b3 : ¬ v 3 := u4x0 h.g2.c169 (neg2 b4) (neg2 b17) (neg2 b18)
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  have b157 : ¬ v 157 := u2x0 h.g9.c827 b85
  have b1 : v 1 := u12x0 (d11513 v h) b414 b2 b327 b324 b3 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  have b35 : ¬ v 35 := u14x0 (d11517 v h) (neg2 b1) b157 b3 (neg2 b4) b159 b124 b123 b108 (neg2 b6) b2 (neg2 b5) b142 (neg2 b575)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b89 : v 89 := u5x2 (d10698 v h) (neg2 b61) b291 b292 (neg2 b287)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b45 : v 45 := u5x0 (d10169 v h) (neg2 b347) (neg2 b89) b559 b560
  have b48 : v 48 := u5x0 (d10174 v h) (neg2 b365) (neg2 b89) b559 b560
  exact u4x4 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d11519 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 1 ∨ ¬ v 138 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b89 : v 89 := u5x2 (d10698 v h) (neg2 b61) b291 b292 (neg2 b287)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g1.c114 (neg2 b1) (neg2 b5) (neg2 b41)
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b45 : v 45 := u5x0 (d10169 v h) (neg2 b347) (neg2 b89) b559 b560
  have b48 : v 48 := u5x0 (d10174 v h) (neg2 b365) (neg2 b89) b559 b560
  exact u4x4 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d11520 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ v 2 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b1 : v 1 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b4 : ¬ v 4 := u5x0 (d11518 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : ¬ v 3 := u4x2 h.g0.c2 (neg2 b1) (neg2 b5) (neg2 b6)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b35 : v 35 := u6x0 (d11519 v h) (neg2 b1) (neg2 b138) (neg2 b287) (neg2 b376) (neg2 b575)
  have b33 : ¬ v 33 := u4x2 h.g1.c86 (neg2 b1) (neg2 b5) (neg2 b35)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : ¬ v 107 := u2x0 h.g7.c649 b12
  have b109 : v 109 := u6x2 (d9784 v h) b58 (neg2 b72) b108 b3 b107
  have b98 : v 98 := u2x1 h.g7.c653 (neg2 b109)
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  have b9 : v 9 := u5x1 (d10004 v h) (neg2 b98) b243 b242 b241
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b21 : ¬ v 21 := u4x3 h.g0.c32 (neg2 b1) (neg2 b9) (neg2 b17)
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  exact u2x2 h.g29.c2527 b379 b63

theorem d11521 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 1 ∨ v 414 ∨ ¬ v 92 ∨ v 2 ∨ v 324 ∨ v 542 ∨ ¬ v 84 ∨ v 328 ∨ v 539 ∨ ¬ v 376 ∨ v 325 := by
  apply Classical.byContradiction
  intro rejected
  have b3 : ¬ v 3 := fun z => rejected (Or.inl z)
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b324 : ¬ v 324 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b328 : ¬ v 328 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b325 : ¬ v 325 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b327 : ¬ v 327 := u3x0 h.g19.c1693 (neg2 b92) b3
  exact u12x12 (d11513 v h) b1 b414 b2 b327 b324 b3 b542 (neg2 b84) b328 b539 (neg2 b376) b325

theorem d11523 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 11 ∨ v 12 ∨ v 285 ∨ v 438 ∨ ¬ v 6 ∨ v 2 ∨ ¬ v 5 ∨ v 282 ∨ v 306 ∨ v 542 ∨ ¬ v 84 ∨ v 539 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b98 : v 98 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b11 : ¬ v 11 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : ¬ v 12 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b285 : ¬ v 285 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b438 : ¬ v 438 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b282 : ¬ v 282 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b306 : ¬ v 306 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b142 : ¬ v 142 := u2x0 h.g9.c786 (neg2 b84)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b144 : ¬ v 144 := u2x0 h.g9.c792 (neg2 b98)
  have b286 : ¬ v 286 := u3x0 h.g15.c1372 (neg2 b98) b2
  have b310 : ¬ v 310 := u3x0 h.g17.c1553 (neg2 b98) b11
  have b143 : v 143 := u6x3 (d9808 v h) b78 (neg2 b57) b144 b2 b142
  have b281 : ¬ v 281 := u7x2 (d10017 v h) (neg2 b84) b2 b286 b283 b282 b285
  have b305 : ¬ v 305 := u6x3 (d10047 v h) b12 (neg2 b92) b310 b307 b306
  have b13 : v 13 := u2x1 h.g9.c790 (neg2 b143)
  have b437 : ¬ v 437 := u2x0 h.g25.c2257 b281
  have b540 : v 540 := u5x2 (d10127 v h) b305 b542 b539 (neg2 b84)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b60 : v 60 := u5x0 (d9920 v h) (neg2 b381) b438 b14 b437
  exact u3x3 h.g31.c2680 (neg2 b540) (neg2 b60) b2

theorem d11524 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 323 ∨ ¬ v 35 ∨ v 2 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b540 : v 540 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b323 : ¬ v 323 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b1 : ¬ v 1 := u5x0 (d11520 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b3 : v 3 := u12x0 (d11521 v h) b1 b414 (neg2 b92) b2 b324 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b4 : ¬ v 4 := u5x0 (d11518 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b64 : v 64 := u2x1 h.g31.c2677 (neg2 b540)
  have b411 : v 411 := u7x5 (d11512 v h) (neg2 b540) b386 b1 b414 b2 (neg2 b376)
  have b572 : ¬ v 572 := u3x0 h.g34.c3022 (neg2 b64) b12
  have b373 : ¬ v 373 := u3x0 h.g23.c2053 (neg2 b64) b11
  have b14 : v 14 := u3x2 h.g24.c2171 (neg2 b411) (neg2 b381)
  have b374 : v 374 := u5x2 (d10307 v h) (neg2 b376) b2 b375 b373
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b311 : ¬ v 311 := u3x1 h.g23.c2062 (neg2 b374) b13
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  exact u2x2 h.g34.c3032 (neg2 b574) b359

theorem d11525 (v : Nat → Prop) (h : Inputs v) : v 323 ∨ ¬ v 35 ∨ v 2 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b323 : ¬ v 323 := fun z => rejected (Or.inl z)
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b1 : ¬ v 1 := u5x0 (d11520 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b3 : v 3 := u12x0 (d11521 v h) b1 b414 (neg2 b92) b2 b324 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b434 : ¬ v 434 := u2x0 h.g25.c2249 b329
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b386 : ¬ v 386 := u2x0 h.g23.c2079 b323
  have b540 : ¬ v 540 := u7x0 (d11524 v h) b323 (neg2 b35) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b385 : ¬ v 385 := u2x0 h.g23.c2076 b275
  have b433 : ¬ v 433 := u2x0 h.g25.c2247 (neg2 b305)
  have b373 : v 373 := u5x4 (d10307 v h) (neg2 b376) b2 b374 b375
  have b60 : ¬ v 60 := u5x0 (d9715 v h) (neg2 b376) b385 b386 b2
  have b380 : ¬ v 380 := u5x1 (d9916 v h) b60 b12 b434 b433
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  exact u2x2 h.g30.c2653 b380 b64

theorem d11526 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ v 2 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b2 : ¬ v 2 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b1 : ¬ v 1 := u5x0 (d11520 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b3 : v 3 := u12x0 (d11521 v h) b1 b414 (neg2 b92) b2 b324 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  have b4 : ¬ v 4 := u5x0 (d11518 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b285 : ¬ v 285 := u3x0 h.g15.c1366 (neg2 b92) b4
  have b438 : ¬ v 438 := u2x0 h.g25.c2260 b329
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g9.c768 (neg2 b138) b2
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b282 : ¬ v 282 := u2x0 h.g15.c1337 (neg2 b61)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b98 : ¬ v 98 := u14x0 (d11523 v h) b11 b12 b285 b438 (neg2 b6) b2 (neg2 b5) b282 b306 b542 (neg2 b84) b539 (neg2 b575)
  have b134 : ¬ v 134 := u2x0 h.g8.c723 b98
  have b51 : ¬ v 51 := u8x1 (d11409 v h) (neg2 b6) (neg2 b35) (neg2 b3) b134 b124 b91 (neg2 b575)
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b323 : v 323 := u6x0 (d11525 v h) (neg2 b35) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  exact u7x7 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327 (neg2 b323)

theorem d11527 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b2 : ¬ v 2 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b330 : ¬ v 330 := u2x0 h.g19.c1709 (neg2 b61)
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b334 : ¬ v 334 := u2x0 h.g19.c1743 b104
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b137 : ¬ v 137 := u3x0 h.g8.c761 (neg2 b84) b2
  have b138 : v 138 := u4x1 (d11432 v h) b2 (neg2 b84) b136
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b243 : ¬ v 243 := u3x0 (d11002 v h) (neg2 b138) b206
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b333 : ¬ v 333 := u3x0 (d11516 v h) (neg2 b6) (neg2 b138)
  have b329 : ¬ v 329 := u7x4 (d10073 v h) (neg2 b84) b2 b334 b331 b333 b330
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b1 : ¬ v 1 := u5x0 (d11520 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b3 : v 3 := u12x0 (d11521 v h) b1 b414 (neg2 b92) b2 b324 b542 (neg2 b84) b328 b539 (neg2 b376) b325
  have b35 : ¬ v 35 := u5x0 (d11526 v h) b2 (neg2 b287) (neg2 b376) (neg2 b575)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b292 : ¬ v 292 := u4x1 (d11424 v h) b35 (neg2 b173) b81
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b89 : v 89 := u5x2 (d10698 v h) (neg2 b61) b291 b292 (neg2 b287)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b560 : ¬ v 560 := u3x0 h.g33.c2886 (neg2 b61) b43
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b45 : v 45 := u5x0 (d10169 v h) (neg2 b347) (neg2 b89) b559 b560
  have b48 : v 48 := u5x0 (d10174 v h) (neg2 b365) (neg2 b89) b559 b560
  exact u4x4 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d11529 (v : Nat → Prop) (h : Inputs v) : v 587 ∨ v 588 ∨ ¬ v 96 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 365 ∨ ¬ v 347 := by
  apply Classical.byContradiction
  intro rejected
  have b587 : ¬ v 587 := fun z => rejected (Or.inl z)
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inl z))
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b45 : v 45 := u5x0 (d10225 v h) (neg2 b347) (neg2 b96) b587 b588
  have b48 : v 48 := u5x0 (d10229 v h) (neg2 b365) (neg2 b96) b587 b588
  exact u4x4 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b45) (neg2 b48)

theorem d11530 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b587 : v 587 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b41 : v 41 := u2x1 (d8460 v h) (neg2 b587)
  have b42 : v 42 := u3x2 h.g36.c3173 (neg2 b587) (neg2 b376)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d11532 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 85 ∨ ¬ v 86 ∨ ¬ v 3 ∨ v 360 ∨ v 364 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b359 : v 359 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b360 : ¬ v 360 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b14 : v 14 := u6x0 (d10107 v h) (neg2 b85) b364 (neg2 b359) b361 b360
  have b23 : v 23 := u6x0 (d10110 v h) (neg2 b86) b364 (neg2 b359) b361 b360
  exact u4x4 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17) (neg2 b23)

theorem d11533 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b583 : v 583 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x1 (d8439 v h) (neg2 b583)
  have b34 : v 34 := u3x2 h.g35.c3132 (neg2 b583) (neg2 b376)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11534 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 35 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b584 : ¬ v 584 := u3x0 h.g36.c3142 (neg2 b61) b35
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b173 : ¬ v 173 := u3x0 h.g10.c909 (neg2 b95) b35
  have b586 : v 586 := u6x2 (d10217 v h) b35 (neg2 b287) (neg2 b95) b584 b583
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b23 : v 23 := u6x0 (d10110 v h) (neg2 b86) b364 (neg2 b359) b361 b360
  have b13 : v 13 := u6x0 (d10106 v h) (neg2 b84) b364 (neg2 b359) b361 b360
  exact u4x4 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18) (neg2 b23)

theorem d11536 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 365 ∨ v 194 ∨ v 35 ∨ ¬ v 2 ∨ v 548 ∨ v 19 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2757 (neg2 b381) b23
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b39 : ¬ v 39 := u4x2 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b40)
  have b550 : ¬ v 550 := u3x0 h.g32.c2783 (neg2 b365) b24
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b86 : ¬ v 86 := u6x2 (d10148 v h) b19 (neg2 b287) b548 b547 b550
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d11537 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 37 ∨ ¬ v 365 ∨ v 194 ∨ v 248 ∨ ¬ v 347 ∨ v 35 ∨ ¬ v 2 ∨ v 548 ∨ v 19 ∨ v 247 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b40 : v 40 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b194 : ¬ v 194 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b547 : ¬ v 547 := u3x0 h.g32.c2757 (neg2 b381) b23
  have b15 : ¬ v 15 := u12x0 (d11536 v h) (neg2 b13) (neg2 b40) (neg2 b365) b194 b35 (neg2 b2) b548 b19 (neg2 b287) (neg2 b18) (neg2 b575)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b39 : ¬ v 39 := u4x3 h.g1.c108 (neg2 b9) (neg2 b13) (neg2 b37)
  have b550 : ¬ v 550 := u3x0 h.g32.c2781 (neg2 b347) b21
  have b193 : ¬ v 193 := u2x0 h.g11.c970 b39
  have b86 : ¬ v 86 := u6x2 (d10148 v h) b19 (neg2 b287) b548 b547 b550
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  exact u2x2 h.g11.c965 (neg2 b192) b86

theorem d11538 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 35 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b95 : ¬ v 95 := u5x0 (d11534 v h) b35 (neg2 b287) (neg2 b376) (neg2 b575)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b13 : ¬ v 13 := u15x0 (d11537 v h) (neg2 b40) (neg2 b37) (neg2 b365) b194 b248 (neg2 b347) b35 (neg2 b2) b548 b19 b247 (neg2 b287) (neg2 b18) (neg2 b575)
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b369 : v 369 := u6x5 (d10115 v h) b15 (neg2 b84) (neg2 b365) b367 b366
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b36 : ¬ v 36 := u4x2 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b37)
  have b51 : v 51 := u9x0 (d11446 v h) (neg2 b61) (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b378 : ¬ v 378 := u3x1 h.g34.c3052 (neg2 b575) b20
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b52 : ¬ v 52 := u4x3 h.g1.c154 (neg2 b5) (neg2 b7) (neg2 b51)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b591 : ¬ v 591 := u3x0 h.g36.c3215 (neg2 b376) b50
  have b299 : ¬ v 299 := u5x2 (d8303 v h) b53 (neg2 b97) (neg2 b63) b591
  have b526 : ¬ v 526 := u2x0 h.g30.c2618 b52
  have b525 : ¬ v 525 := u2x0 h.g30.c2613 b299
  exact u5x5 (d9987 v h) (neg2 b62) b379 b36 b526 b525

theorem d11539 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : ¬ v 35 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b348 : ¬ v 348 := u2x0 h.g21.c1844 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b509 : ¬ v 509 := u3x0 h.g29.c2563 (neg2 b287) b35
  have b508 : ¬ v 508 := u3x0 h.g29.c2555 (neg2 b61) b35
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b335 : ¬ v 335 := u5x1 (d10121 v h) b35 b509 b508 b507
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b95 : ¬ v 95 := u5x0 (d11534 v h) b35 (neg2 b287) (neg2 b376) (neg2 b575)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b614 : v 614 := u5x3 (d11437 v h) b35 (neg2 b61) (neg2 b102) (neg2 b287)
  have b292 : ¬ v 292 := u3x0 h.g16.c1421 (neg2 b102) b35
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  have b37 : v 37 := u3x2 h.g39.c3457 (neg2 b614) (neg2 b347)
  have b40 : v 40 := u5x0 (d10123 v h) (neg2 b365) b509 b508 b507
  have b15 : v 15 := u5x0 (d11538 v h) b35 (neg2 b287) (neg2 b376) (neg2 b575)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b9 : ¬ v 9 := u4x0 h.g1.c109 (neg2 b15) (neg2 b37) (neg2 b40)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b351 : v 351 := u7x5 (d10092 v h) b9 (neg2 b84) b352 (neg2 b347) b349 b348
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b97 : v 97 := u2x1 h.g21.c1871 (neg2 b351)
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b51 : v 51 := u9x0 (d11446 v h) (neg2 b61) (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b45 : ¬ v 45 := u4x2 h.g6.c529 (neg2 b37) (neg2 b40) (neg2 b48)
  have b138 : ¬ v 138 := u3x0 h.g9.c773 (neg2 b97) b50
  have b137 : v 137 := u5x2 (d10394 v h) b50 (neg2 b77) b136 b138
  have b89 : ¬ v 89 := u3x1 h.g8.c765 (neg2 b137) b42
  have b96 : ¬ v 96 := u3x1 h.g21.c1877 (neg2 b351) b45
  have b291 : v 291 := u6x2 (d10021 v h) b89 b292 b289 b288 (neg2 b287)
  exact u2x2 h.g16.c1409 (neg2 b291) b96

theorem d11540 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 365 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b474 : ¬ v 474 := u2x0 h.g27.c2398 (neg2 b365)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b508 : ¬ v 508 := u3x0 h.g29.c2559 (neg2 b66) b40
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b445 : v 445 := u5x2 (d10349 v h) b24 (neg2 b365) b443 b444
  have b509 : v 509 := u5x2 (d10123 v h) b40 (neg2 b365) b508 b507
  have b42 : ¬ v 42 := u4x2 h.g1.c125 (neg2 b2) (neg2 b15) (neg2 b48)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b21 : v 21 := u3x2 h.g26.c2312 (neg2 b445) (neg2 b299)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b540 : v 540 := u6x3 (d10133 v h) b9 (neg2 b299) b542 b539 (neg2 b84)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b63 : ¬ v 63 := u3x1 h.g31.c2683 (neg2 b540) b9
  have b373 : ¬ v 373 := u2x0 h.g23.c2047 b59
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b347 : v 347 := u2x1 h.g30.c2594 (neg2 b518)
  exact u3x3 h.g23.c2068 (neg2 b375) (neg2 b347) b9

theorem d11541 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 237 ∨ v 207 ∨ ¬ v 51 ∨ ¬ v 369 ∨ ¬ v 35 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b369 : v 369 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b238 : ¬ v 238 := u2x0 h.g13.c1135 (neg2 b97)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b40 : v 40 := u3x2 h.g22.c2013 (neg2 b369) (neg2 b95)
  have b56 : ¬ v 56 := u4x3 h.g6.c550 (neg2 b35) (neg2 b40) (neg2 b51)
  have b239 : ¬ v 239 := u2x0 h.g13.c1139 b56
  have b52 : v 52 := u6x2 (d9876 v h) b80 (neg2 b77) b238 b237 b239
  have b36 : ¬ v 36 := u4x1 h.g6.c546 (neg2 b35) (neg2 b51) (neg2 b52)
  have b208 : ¬ v 208 := u3x0 h.g12.c1047 (neg2 b95) b36
  exact u4x4 (d10313 v h) b36 b208 b207 b206

theorem d11542 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b366 : ¬ v 366 := u2x0 h.g22.c1981 (neg2 b61)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b15 : ¬ v 15 := u5x0 (d11540 v h) (neg2 b365) (neg2 b287) (neg2 b376) (neg2 b575)
  have b369 : v 369 := u6x5 (d10115 v h) b15 (neg2 b84) (neg2 b365) b367 b366
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b91 : ¬ v 91 := u3x1 h.g22.c2009 (neg2 b369) b15
  have b51 : v 51 := u9x0 (d11446 v h) (neg2 b61) (neg2 b2) (neg2 b97) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b138 : ¬ v 138 := u3x0 h.g9.c773 (neg2 b97) b50
  have b137 : v 137 := u5x2 (d10394 v h) b50 (neg2 b77) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b95 : ¬ v 95 := u7x0 (d11541 v h) b237 b207 (neg2 b51) (neg2 b369) (neg2 b35) (neg2 b575)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b6 : ¬ v 6 := u15x9 (d11444 v h) b95 b243 b257 b91 (neg2 b35) (neg2 b3) b252 (neg2 b2) (neg2 b97) (neg2 b5) b247 (neg2 b287) (neg2 b376) (neg2 b575)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b546 : v 546 := u6x2 (d10141 v h) b6 (neg2 b287) b544 b543 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b24 : v 24 := u3x2 h.g22.c2011 (neg2 b369) (neg2 b93)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d11543 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ ¬ v 137 ∨ ¬ v 51 ∨ v 249 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b249 : ¬ v 249 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b365 : ¬ v 365 := u4x0 (d11542 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b258 : ¬ v 258 := u2x0 h.g14.c1230 b95
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  have b461 : v 461 := u5x3 (d9939 v h) (neg2 b63) b377 b21 b462
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b321 : v 321 := u6x5 (d10057 v h) b16 (neg2 b85) (neg2 b317) b318 b319
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b96 : v 96 := u2x1 h.g18.c1636 (neg2 b321)
  exact u4x4 (d10223 v h) b359 (neg2 b96) b587 b588

theorem d11544 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 228 ∨ v 123 ∨ v 158 ∨ v 599 ∨ v 227 ∨ v 207 ∨ ¬ v 3 ∨ ¬ v 97 ∨ v 50 ∨ ¬ v 51 ∨ v 214 ∨ v 602 ∨ ¬ v 35 ∨ ¬ v 5 ∨ ¬ v 61 ∨ v 212 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b158 : ¬ v 158 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b50 : ¬ v 50 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b168 : ¬ v 168 := u2x0 h.g10.c859 (neg2 b97)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b54 : ¬ v 54 := u4x3 h.g6.c548 (neg2 b35) (neg2 b38) (neg2 b51)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b167 : ¬ v 167 := u2x0 h.g10.c857 b54
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b169 : v 169 := u6x3 (d9828 v h) b78 (neg2 b77) b168 b167 b50
  have b91 : ¬ v 91 := u2x1 h.g12.c1065 (neg2 b213)
  have b99 : v 99 := u2x1 h.g10.c861 (neg2 b169)
  have b6 : ¬ v 6 := u11x8 (d11447 v h) (neg2 b36) b124 b91 (neg2 b35) (neg2 b51) b207 (neg2 b3) (neg2 b97) (neg2 b5) (neg2 b575)
  have b600 : v 600 := u6x3 (d10252 v h) b6 (neg2 b287) b602 (neg2 b99) b599
  exact u3x3 h.g37.c3316 (neg2 b600) (neg2 b61) b6

theorem d11545 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 51 ∨ v 15 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b97 : v 97 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b50 : ¬ v 50 := u4x2 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b51)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b365 : ¬ v 365 := u4x0 (d11542 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b273 : ¬ v 273 := u2x0 h.g14.c1273 (neg2 b97)
  have b138 : ¬ v 138 := u3x0 h.g9.c773 (neg2 b97) b50
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b95 : v 95 := u7x0 (d11543 v h) (neg2 b137) (neg2 b51) b249 (neg2 b287) (neg2 b376) (neg2 b575)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b102 : ¬ v 102 := u20x0 (d11544 v h) b228 b123 b158 b599 b227 b207 (neg2 b3) (neg2 b97) b50 (neg2 b51) b214 b602 (neg2 b35) (neg2 b5) (neg2 b61) b212 (neg2 b287) (neg2 b18) (neg2 b575)
  have b274 : ¬ v 274 := u2x0 h.g14.c1275 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  have b173 : ¬ v 173 := u5x3 (d8977 v h) (neg2 b243) (neg2 b53) (neg2 b51) (neg2 b61)
  have b9 : ¬ v 9 := u4x1 h.g1.c155 (neg2 b5) (neg2 b51) (neg2 b53)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  exact u12x12 (d11493 v h) b102 b9 (neg2 b3) b252 b88 (neg2 b2) (neg2 b6) b247 (neg2 b5) (neg2 b61) (neg2 b18) (neg2 b575)

theorem d11546 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 237 ∨ v 207 ∨ ¬ v 95 ∨ v 550 ∨ ¬ v 51 ∨ v 214 ∨ ¬ v 35 ∨ ¬ v 2 ∨ v 548 ∨ v 19 ∨ ¬ v 5 ∨ v 212 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inl z))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b55 : ¬ v 55 := u4x3 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51)
  have b547 : ¬ v 547 := u3x0 h.g32.c2757 (neg2 b381) b23
  have b238 : ¬ v 238 := u2x0 h.g13.c1136 b55
  have b86 : ¬ v 86 := u6x2 (d10148 v h) b19 (neg2 b287) b548 b547 b550
  have b239 : v 239 := u6x5 (d9876 v h) b80 (neg2 b77) b52 b238 b237
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b101 : v 101 := u2x1 h.g13.c1137 (neg2 b239)
  have b56 : v 56 := u2x1 h.g13.c1139 (neg2 b239)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b40 : ¬ v 40 := u4x1 h.g6.c550 (neg2 b35) (neg2 b51) (neg2 b56)
  have b38 : ¬ v 38 := u9x1 (d11425 v h) (neg2 b243) b154 b207 b153 (neg2 b173) (neg2 b2) (neg2 b5) (neg2 b575)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  exact u7x7 (d11410 v h) b38 b158 b159 b124 b123 (neg2 b18) (neg2 b575)

theorem d11547 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 550 ∨ ¬ v 51 ∨ v 214 ∨ v 606 ∨ ¬ v 35 ∨ ¬ v 2 ∨ v 19 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 69 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b214 : ¬ v 214 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b606 : ¬ v 606 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b548 : ¬ v 548 := u3x0 h.g32.c2763 (neg2 b61) b19
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b138 : ¬ v 138 := u3x0 h.g9.c771 (neg2 b95) b34
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b243 : ¬ v 243 := u16x0 (d11546 v h) b237 b207 (neg2 b95) b550 (neg2 b51) b214 (neg2 b35) (neg2 b2) b548 b19 (neg2 b5) b212 (neg2 b287) (neg2 b18) (neg2 b575)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b52 : ¬ v 52 := u4x3 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b55 : ¬ v 55 := u4x3 h.g1.c157 (neg2 b5) (neg2 b13) (neg2 b51)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b547 : ¬ v 547 := u3x0 h.g32.c2757 (neg2 b381) b23
  have b603 : ¬ v 603 := u3x0 h.g38.c3352 (neg2 b381) b23
  have b238 : ¬ v 238 := u2x0 h.g13.c1136 b55
  have b86 : ¬ v 86 := u6x2 (d10148 v h) b19 (neg2 b287) b548 b547 b550
  have b100 : ¬ v 100 := u6x2 (d10261 v h) b19 (neg2 b287) b604 b603 b606
  have b239 : v 239 := u6x5 (d9876 v h) b80 (neg2 b77) b52 b238 b237
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b187 : ¬ v 187 := u2x0 h.g11.c951 b86
  have b189 : ¬ v 189 := u2x0 h.g11.c957 b100
  have b101 : v 101 := u2x1 h.g13.c1137 (neg2 b239)
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b27 : v 27 := u6x5 (d9841 v h) b79 (neg2 b74) b189 b188 b187
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b30 : ¬ v 30 := u5x1 (d9406 v h) (neg2 b173) (neg2 b38) (neg2 b95) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b152 : ¬ v 152 := u2x0 h.g9.c815 b30
  exact u6x6 (d9817 v h) b78 (neg2 b74) b154 b153 b152 b26

theorem d11548 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 15 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b51 : v 51 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b365 : ¬ v 365 := u4x0 (d11542 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b97 : ¬ v 97 := u6x0 (d11545 v h) (neg2 b51) b15 (neg2 b287) (neg2 b376) (neg2 b575)
  have b353 : ¬ v 353 := u5x3 (d10098 v h) b97 b354 b355 b358
  have b550 : ¬ v 550 := u2x0 h.g32.c2776 b353
  have b95 : ¬ v 95 := u14x0 (d11547 v h) b550 (neg2 b51) b214 b606 (neg2 b35) (neg2 b2) b19 (neg2 b5) (neg2 b61) (neg2 b69) (neg2 b287) (neg2 b18) (neg2 b575)
  have b243 : ¬ v 243 := u2x0 h.g13.c1181 b95
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b137 : ¬ v 137 := u7x1 (d11543 v h) b95 (neg2 b51) b249 (neg2 b287) (neg2 b376) (neg2 b575)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b37 : ¬ v 37 := u4x3 h.g1.c99 (neg2 b5) (neg2 b9) (neg2 b35)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b53 : ¬ v 53 := u4x3 h.g1.c155 (neg2 b5) (neg2 b9) (neg2 b51)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b379 : ¬ v 379 := u3x1 h.g35.c3053 (neg2 b575) b21
  have b462 : ¬ v 462 := u2x0 h.g27.c2366 b53
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b461 : v 461 := u5x3 (d9939 v h) (neg2 b63) b377 b21 b462
  have b612 : ¬ v 612 := u3x0 h.g39.c3441 (neg2 b63) b37
  have b45 : v 45 := u2x1 h.g27.c2363 (neg2 b461)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b43 : ¬ v 43 := u4x2 h.g1.c127 (neg2 b5) (neg2 b9) (neg2 b45)
  have b321 : v 321 := u6x5 (d10059 v h) b15 (neg2 b84) (neg2 b317) b318 b319
  have b96 : ¬ v 96 := u3x1 h.g10.c910 (neg2 b173) b43
  exact u2x2 h.g18.c1636 (neg2 b321) b96

theorem d11549 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 410 ∨ v 15 ∨ v 1 ∨ v 542 ∨ ¬ v 84 ∨ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b410 : ¬ v 410 := fun z => rejected (Or.inr (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b409 : ¬ v 409 := u2x0 h.g24.c2143 (neg2 b317)
  have b540 : v 540 := u6x3 (d10134 v h) b15 (neg2 b317) b542 b539 (neg2 b84)
  have b59 : ¬ v 59 := u3x1 h.g31.c2679 (neg2 b540) b1
  have b66 : ¬ v 66 := u3x1 h.g31.c2685 (neg2 b540) b15
  have b382 : ¬ v 382 := u5x1 (d9726 v h) b59 b409 b410 b15
  exact u2x2 h.g37.c3247 b382 b66

theorem d11550 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 15 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b539 : ¬ v 539 := u4x0 (d11399 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b542 : ¬ v 542 := u6x1 (d11451 v h) b358 (neg2 b84) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b324 : ¬ v 324 := u2x0 h.g19.c1664 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b325 : ¬ v 325 := u2x0 h.g19.c1676 b83
  have b328 : ¬ v 328 := u2x0 h.g19.c1698 b104
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b51 : ¬ v 51 := u5x0 (d11548 v h) b15 (neg2 b287) (neg2 b376) (neg2 b575)
  have b97 : ¬ v 97 := u9x3 (d11446 v h) b51 (neg2 b61) (neg2 b2) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b327 : ¬ v 327 := u2x0 h.g19.c1691 b97
  have b323 : ¬ v 323 := u7x6 (d10064 v h) (neg2 b84) b1 b328 b325 b324 b327
  have b410 : ¬ v 410 := u2x0 h.g24.c2145 b323
  have b317 : ¬ v 317 := u7x0 (d11549 v h) b410 b15 b1 b542 (neg2 b84) b539
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b365 : ¬ v 365 := u4x0 (d11542 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b306 : ¬ v 306 := u2x0 h.g17.c1517 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b307 : ¬ v 307 := u2x0 h.g17.c1529 b82
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b66 : v 66 := u2x1 h.g39.c3435 (neg2 b612)
  have b540 : ¬ v 540 := u3x0 h.g31.c2685 (neg2 b66) b15
  have b373 : ¬ v 373 := u3x0 h.g23.c2055 (neg2 b66) b15
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b305 : v 305 := u5x0 (d10127 v h) b542 b540 b539 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b39 : ¬ v 39 := u4x3 h.g1.c101 (neg2 b5) (neg2 b13) (neg2 b35)
  have b615 : ¬ v 615 := u2x0 h.g39.c3461 b382
  have b123 : ¬ v 123 := u2x0 h.g8.c694 b39
  have b158 : ¬ v 158 := u2x0 h.g9.c832 b39
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b588 : ¬ v 588 := u2x0 h.g36.c3179 b65
  have b11 : ¬ v 11 := u4x1 h.g1.c100 (neg2 b5) (neg2 b35) (neg2 b38)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b563 : ¬ v 563 := u2x0 h.g33.c2909 b380
  have b616 : ¬ v 616 := u4x0 (d10908 v h) (neg2 b612) (neg2 b64) (neg2 b61)
  have b90 : ¬ v 90 := u5x2 (d10180 v h) b51 (neg2 b287) b564 b563
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b310 : ¬ v 310 := u2x0 h.g17.c1552 b103
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  exact u5x5 (d10042 v h) b96 b310 (neg2 b305) b307 b306

theorem d11551 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : ¬ v 15 := fun z => rejected (Or.inl z)
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b51 : ¬ v 51 := u5x0 (d11548 v h) b15 (neg2 b287) (neg2 b376) (neg2 b575)
  have b97 : ¬ v 97 := u9x3 (d11446 v h) b51 (neg2 b61) (neg2 b2) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  have b353 : ¬ v 353 := u5x3 (d10098 v h) b97 b354 b355 b358
  have b546 : ¬ v 546 := u2x0 h.g31.c2735 b353
  have b102 : ¬ v 102 := u5x0 (d11550 v h) b15 (neg2 b287) (neg2 b376) (neg2 b575)
  have b259 : ¬ v 259 := u2x0 h.g14.c1233 b102
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b36 : v 36 := u3x2 h.g12.c1047 (neg2 b208) (neg2 b95)
  have b7 : ¬ v 7 := u4x1 h.g1.c98 (neg2 b5) (neg2 b35) (neg2 b36)
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b13 : v 13 := u2x1 h.g12.c1066 (neg2 b213)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b6 : ¬ v 6 := u12x6 (d11493 v h) b102 b9 (neg2 b3) b252 b88 (neg2 b2) b247 (neg2 b5) (neg2 b61) (neg2 b18) (neg2 b575)
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  exact u6x6 (d10141 v h) b6 (neg2 b287) b546 b544 b543 (neg2 b85)

theorem d11552 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 546 ∨ v 543 ∨ ¬ v 85 ∨ ¬ v 61 ∨ ¬ v 287 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b546 : ¬ v 546 := fun z => rejected (Or.inr (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2722 (neg2 b61) b6
  exact u6x6 (d10141 v h) b6 (neg2 b287) b546 b544 b543 (neg2 b85)

theorem d11553 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 3 ∨ v 88 ∨ v 102 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 61 ∨ v 247 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b9 : v 9 := u12x1 (d11493 v h) b102 (neg2 b3) b252 b88 (neg2 b2) (neg2 b6) b247 (neg2 b5) (neg2 b61) (neg2 b18) (neg2 b575)
  have b21 : v 21 := u13x2 (d9005 v h) b102 b81 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  exact u4x4 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18) (neg2 b21)

theorem d11554 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 599 ∨ v 159 ∨ v 124 ∨ v 602 ∨ v 34 ∨ ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 69 ∨ ¬ v 287 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b599 : ¬ v 599 := fun z => rejected (Or.inr (Or.inl z))
  have b159 : ¬ v 159 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b124 : ¬ v 124 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b602 : ¬ v 602 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b136 : ¬ v 136 := u2x0 h.g8.c752 b78
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b243 : v 243 := u4x1 (d10000 v h) b102 b242 b241
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u3x1 (d11002 v h) (neg2 b243) b206
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b6 : ¬ v 6 := u10x0 (d11553 v h) (neg2 b3) b88 b102 (neg2 b2) (neg2 b5) (neg2 b61) b247 (neg2 b18) (neg2 b575)
  have b600 : ¬ v 600 := u3x0 h.g37.c3316 (neg2 b61) b6
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b99 : ¬ v 99 := u6x4 (d10252 v h) b6 (neg2 b287) b602 b600 b599
  have b154 : v 154 := u9x2 (d11425 v h) (neg2 b243) (neg2 b38) b207 b153 (neg2 b173) (neg2 b2) (neg2 b5) (neg2 b575)
  exact u2x2 h.g9.c819 (neg2 b154) b99

theorem d11555 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 543 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 137 ∨ ¬ v 102 ∨ v 24 ∨ v 365 ∨ v 19 ∨ v 443 ∨ ¬ v 61 ∨ v 340 ∨ v 358 ∨ ¬ v 287 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : ¬ v 6 := fun z => rejected (Or.inl z)
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b358 : ¬ v 358 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b615 : ¬ v 615 := u2x0 h.g39.c3461 b382
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b354 : ¬ v 354 := u2x0 h.g21.c1889 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b355 : ¬ v 355 := u2x0 h.g21.c1901 b83
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b413 : ¬ v 413 := u3x0 h.g24.c2184 (neg2 b287) b6
  have b173 : v 173 := u3x1 (d9424 v h) b6 (neg2 b137)
  have b546 : v 546 := u6x1 (d11552 v h) b6 b543 (neg2 b85) (neg2 b61) (neg2 b287)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b335 : ¬ v 335 := u3x1 h.g31.c2738 (neg2 b546) b6
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b292 : v 292 := u12x7 (d5727 v h) b19 b337 b289 b443 b444 b336 b288 b340 (neg2 b93) (neg2 b85) b6
  have b22 : v 22 := u6x0 (d10100 v h) (neg2 b93) b354 b355 (neg2 b353) b358
  have b445 : v 445 := u4x1 (d10342 v h) b335 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b317 : ¬ v 317 := u3x1 h.g26.c2315 (neg2 b445) b24
  have b411 : v 411 := u5x4 (d10427 v h) (neg2 b61) b6 b414 b413
  have b616 : v 616 := u4x3 (d10279 v h) b365 (neg2 b103) b615
  have b380 : ¬ v 380 := u3x1 h.g24.c2170 (neg2 b411) b12
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b64 : ¬ v 64 := u4x2 (d10908 v h) (neg2 b616) (neg2 b612) (neg2 b61)
  exact u2x2 h.g30.c2653 b380 b64

theorem d11556 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 16 ∨ ¬ v 6 ∨ v 222 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 102 ∨ v 24 ∨ v 614 ∨ ¬ v 35 ∨ ¬ v 2 ∨ ¬ v 5 ∨ v 318 ∨ ¬ v 84 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inl z))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b219 : ¬ v 219 := u2x0 h.g12.c1083 b16
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b317 : ¬ v 317 := u6x2 (d10057 v h) b16 (neg2 b85) b318 b319 b321
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b39 : ¬ v 39 := u4x3 h.g2.c241 (neg2 b6) (neg2 b14) (neg2 b35)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b65 : ¬ v 65 := u3x1 h.g39.c3443 (neg2 b612) b39
  have b31 : ¬ v 31 := u4x3 h.g2.c213 (neg2 b6) (neg2 b14) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b27)
  have b580 : ¬ v 580 := u2x0 h.g35.c3097 b65
  exact u8x8 (d7648 v h) b580 b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1

theorem d11557 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 86 ∨ v 615 ∨ ¬ v 66 ∨ v 24 ∨ ¬ v 15 ∨ v 365 ∨ v 19 ∨ ¬ v 5 ∨ v 377 ∨ v 340 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b377 : ¬ v 377 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b340 : ¬ v 340 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b291 : ¬ v 291 := u3x0 h.g16.c1412 (neg2 b93) b19
  have b335 : ¬ v 335 := u7x3 (d4217 v h) b19 (neg2 b86) b336 b340 b337 (neg2 b93)
  have b292 : v 292 := u9x5 (d5918 v h) (neg2 b61) b444 (neg2 b86) b339 b291 b340 b443 b19
  have b474 : ¬ v 474 := u2x0 h.g27.c2397 b335
  have b103 : v 103 := u2x1 h.g16.c1416 (neg2 b292)
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b616 : v 616 := u4x3 (d10279 v h) b365 (neg2 b103) b615
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b43 : v 43 := u3x2 h.g39.c3480 (neg2 b616) (neg2 b61)
  exact u4x4 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b43) (neg2 b48)

theorem d11558 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 86 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b474 : v 474 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b15 : v 15 := u4x0 (d11551 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b56 : v 56 := u2x1 h.g27.c2399 (neg2 b474)
  have b335 : v 335 := u2x1 h.g27.c2397 (neg2 b474)
  have b51 : ¬ v 51 := u4x2 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b56)
  have b339 : v 339 := u7x5 (d10080 v h) b19 (neg2 b86) b340 b337 (neg2 b335) b336
  have b97 : ¬ v 97 := u9x3 (d11446 v h) b51 (neg2 b61) (neg2 b2) (neg2 b5) (neg2 b287) (neg2 b18) (neg2 b376) (neg2 b17)
  exact u2x2 h.g20.c1781 (neg2 b339) b97

theorem d11559 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b35 : v 35 := u4x0 (d11539 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b365 : ¬ v 365 := u4x0 (d11542 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b15 : v 15 := u4x0 (d11551 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b40 : ¬ v 40 := u4x3 h.g1.c102 (neg2 b5) (neg2 b15) (neg2 b35)
  have b124 : ¬ v 124 := u2x0 h.g8.c697 b40
  have b159 : ¬ v 159 := u2x0 h.g9.c835 b40
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b599 : ¬ v 599 := u2x0 h.g37.c3297 b382
  have b102 : v 102 := u13x0 (d11554 v h) b599 b159 b124 b602 b34 (neg2 b2) (neg2 b5) (neg2 b61) (neg2 b69) (neg2 b287) (neg2 b18) (neg2 b575)
  have b615 : ¬ v 615 := u2x0 h.g39.c3461 b382
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b318 : ¬ v 318 := u2x0 h.g18.c1609 (neg2 b61)
  have b288 : ¬ v 288 := u2x0 h.g16.c1382 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b358 : ¬ v 358 := u2x0 h.g21.c1924 b104
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b6 : v 6 := u15x0 (d11555 v h) b543 b4 (neg2 b3) (neg2 b137) (neg2 b102) b24 b365 b19 b443 (neg2 b61) b340 b358 (neg2 b287) (neg2 b575)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b173 : ¬ v 173 := u16x0 (d11556 v h) b16 (neg2 b6) b222 (neg2 b3) (neg2 b85) (neg2 b102) b24 b614 (neg2 b35) (neg2 b2) (neg2 b5) b318 (neg2 b84) (neg2 b18) (neg2 b575)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b359 : ¬ v 359 := u7x0 (d11532 v h) (neg2 b85) (neg2 b86) (neg2 b3) b360 b364 (neg2 b575)
  have b474 : ¬ v 474 := u5x0 (d11558 v h) (neg2 b86) (neg2 b287) (neg2 b376) (neg2 b575)
  have b473 : v 473 := u5x3 (d9951 v h) (neg2 b66) b377 b24 b474
  have b48 : v 48 := u2x1 h.g27.c2396 (neg2 b473)
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b588 : ¬ v 588 := u3x0 h.g36.c3183 (neg2 b61) b43
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b291 : ¬ v 291 := u2x0 h.g16.c1409 b96
  exact u7x7 (d10024 v h) b19 (neg2 b86) b292 b291 b289 b288 (neg2 b287)

theorem d11560 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ v 197 ∨ v 572 ∨ v 571 ∨ ¬ v 92 ∨ v 199 ∨ v 615 ∨ ¬ v 15 ∨ v 365 ∨ ¬ v 5 ∨ ¬ v 61 ∨ ¬ v 84 ∨ v 364 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b48 : v 48 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b197 : ¬ v 197 := fun z => rejected (Or.inr (Or.inl z))
  have b572 : ¬ v 572 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b571 : ¬ v 571 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b92 : v 92 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b199 : ¬ v 199 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b365 : ¬ v 365 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b364 : ¬ v 364 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b312 : ¬ v 312 := u2x0 h.g17.c1563 (neg2 b61)
  have b360 : ¬ v 360 := u2x0 h.g22.c1935 (neg2 b61)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b313 : ¬ v 313 := u2x0 h.g18.c1575 b82
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b43 : ¬ v 43 := u4x2 h.g1.c130 (neg2 b5) (neg2 b15) (neg2 b48)
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b198 : v 198 := u6x2 (d9848 v h) b79 (neg2 b76) b199 b197 b43
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b47 : v 47 := u2x1 h.g11.c984 (neg2 b198)
  have b316 : ¬ v 316 := u2x0 h.g18.c1598 b103
  have b13 : ¬ v 13 := u4x0 h.g1.c140 (neg2 b15) (neg2 b47) (neg2 b48)
  have b311 : ¬ v 311 := u6x5 (d10050 v h) b13 (neg2 b84) b316 b312 b313
  have b359 : ¬ v 359 := u6x3 (d10106 v h) b13 (neg2 b84) b364 b361 b360
  have b574 : v 574 := u5x1 (d10191 v h) b311 b572 b571 (neg2 b92)
  exact u2x2 h.g34.c3032 (neg2 b574) b359

theorem d11561 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 376 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b104 : ¬ v 104 := u4x0 (d11498 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b340 : ¬ v 340 := u2x0 h.g20.c1788 b104
  have b69 : v 69 := u4x0 (d11507 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b377 : ¬ v 377 := u4x0 (d11514 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b336 : ¬ v 336 := u2x0 h.g20.c1754 (neg2 b61)
  have b5 : v 5 := u5x0 (d11469 v h) (neg2 b61) (neg2 b287) (neg2 b376) (neg2 b575)
  have b19 : ¬ v 19 := u4x0 (d11515 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b604 : ¬ v 604 := u3x0 h.g38.c3357 (neg2 b61) b19
  have b2 : v 2 := u4x0 (d11527 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b365 : ¬ v 365 := u4x0 (d11542 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b606 : ¬ v 606 := u2x0 h.g38.c3370 b365
  have b15 : v 15 := u4x0 (d11551 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b615 : ¬ v 615 := u2x0 h.g39.c3461 b382
  have b603 : ¬ v 603 := u2x0 h.g37.c3338 b382
  have b100 : ¬ v 100 := u6x2 (d10261 v h) b19 (neg2 b287) b604 b603 b606
  have b199 : ¬ v 199 := u2x0 h.g11.c985 b100
  have b137 : ¬ v 137 := u4x0 (d11559 v h) (neg2 b287) (neg2 b376) (neg2 b575)
  have b6 : v 6 := u4x3 (d6263 v h) (neg2 b61) b68 b137
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b4 : ¬ v 4 := u4x2 h.g0.c8 (neg2 b2) (neg2 b5) (neg2 b6)
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b92 : v 92 := u2x1 h.g9.c767 (neg2 b138)
  have b173 : v 173 := u2x1 (d10448 v h) (neg2 b138)
  have b571 : ¬ v 571 := u3x0 h.g34.c3009 (neg2 b376) b4
  have b572 : ¬ v 572 := u3x0 h.g34.c3023 (neg2 b66) b16
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b86 : ¬ v 86 := u12x1 (d11557 v h) (neg2 b93) b615 (neg2 b66) b24 (neg2 b15) b365 b19 (neg2 b5) b377 b340 b337
  have b197 : ¬ v 197 := u2x0 h.g11.c979 b86
  have b48 : ¬ v 48 := u14x0 (d11560 v h) b197 b572 b571 (neg2 b92) b199 b615 (neg2 b15) b365 (neg2 b5) (neg2 b61) (neg2 b84) b364 (neg2 b575)
  have b473 : ¬ v 473 := u2x0 h.g27.c2396 b48
  have b474 : v 474 := u5x4 (d9951 v h) (neg2 b66) b377 b24 b473
  have b56 : v 56 := u2x1 h.g27.c2399 (neg2 b474)
  have b335 : v 335 := u2x1 h.g27.c2397 (neg2 b474)
  have b51 : ¬ v 51 := u4x2 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b56)
  have b50 : ¬ v 50 := u4x2 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b56)
  have b90 : v 90 := u6x0 (d10077 v h) b340 b337 (neg2 b335) b339 b336
  have b564 : ¬ v 564 := u3x0 h.g33.c2928 (neg2 b61) b51
  have b563 : ¬ v 563 := u3x0 h.g33.c2918 (neg2 b376) b50
  exact u5x5 (d10180 v h) b51 (neg2 b287) (neg2 b90) b564 b563

theorem d11567 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b339 : v 339 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b138 : v 138 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b97 : v 97 := u2x1 h.g20.c1781 (neg2 b339)
  have b19 : v 19 := u3x2 h.g20.c1784 (neg2 b339) (neg2 b93)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b50 : v 50 := u3x2 h.g9.c773 (neg2 b138) (neg2 b97)
  exact u4x4 h.g4.c400 (neg2 b18) (neg2 b19) (neg2 b50) (neg2 b51)

theorem d11578 (v : Nat → Prop) (h : Inputs v) : v 321 ∨ ¬ v 317 ∨ ¬ v 69 ∨ ¬ v 376 ∨ v 48 ∨ v 16 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b321 : ¬ v 321 := fun z => rejected (Or.inl z)
  have b317 : v 317 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2189 (neg2 b317) b16
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b560 : ¬ v 560 := u3x0 h.g33.c2890 (neg2 b66) b48
  have b164 : ¬ v 164 := u2x0 h.g9.c849 b48
  have b318 : ¬ v 318 := u2x0 h.g18.c1614 (neg2 b66)
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b85 : ¬ v 85 := u6x1 (d10057 v h) b16 (neg2 b317) b318 b319 b321
  have b89 : v 89 := u5x0 (d10056 v h) (neg2 b317) b318 b319 b321
  have b162 : ¬ v 162 := u2x0 h.g9.c841 b85
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b559 : ¬ v 559 := u3x0 h.g33.c2876 (neg2 b376) b42
  have b329 : ¬ v 329 := u5x1 (d10168 v h) b42 (neg2 b89) b559 b560
  have b163 : v 163 := u6x2 (d9824 v h) b78 (neg2 b76) b162 b42 b164
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b47 : v 47 := u2x1 h.g9.c846 (neg2 b163)
  have b411 : v 411 := u5x4 (d10421 v h) (neg2 b66) b16 b414 b413
  have b3 : v 3 := u2x1 (d8448 v h) (neg2 b411)
  have b14 : v 14 := u3x2 h.g24.c2171 (neg2 b411) (neg2 b381)
  exact u4x4 h.g3.c258 (neg2 b3) (neg2 b14) (neg2 b41) (neg2 b47)

theorem d11579 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 84 ∨ ¬ v 18 ∨ ¬ v 93 ∨ ¬ v 15 ∨ v 16 ∨ v 136 := by
  apply Classical.byContradiction
  intro rejected
  have b321 : v 321 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b24 : v 24 := u3x2 h.g18.c1639 (neg2 b321) (neg2 b93)
  have b92 : ¬ v 92 := u3x1 h.g18.c1638 (neg2 b321) b16
  have b2 : ¬ v 2 := u4x0 h.g0.c41 (neg2 b15) (neg2 b18) (neg2 b24)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  exact u4x4 (d11432 v h) b2 b138 (neg2 b84) b136

theorem d11582 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ v 317 ∨ v 109 ∨ v 5 ∨ ¬ v 19 ∨ v 444 ∨ v 24 ∨ ¬ v 69 ∨ ¬ v 376 ∨ v 336 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b109 : ¬ v 109 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b22 : ¬ v 22 := u4x3 h.g2.c184 (neg2 b6) (neg2 b12) (neg2 b19)
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b380 : ¬ v 380 := u3x1 h.g35.c3054 (neg2 b575) b22
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b340 : v 340 := u7x2 (d10079 v h) b5 (neg2 b84) b337 (neg2 b335) b339 b336
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  have b38 : v 38 := u3x2 h.g39.c3442 (neg2 b612) (neg2 b64)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d11583 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 5 ∨ ¬ v 377 ∨ v 24 ∨ ¬ v 69 ∨ ¬ v 376 ∨ v 48 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : ¬ v 16 := fun z => rejected (Or.inl z)
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b109 : ¬ v 109 := u2x0 h.g7.c655 b16
  have b184 : ¬ v 184 := u2x0 h.g11.c945 b16
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  have b317 : ¬ v 317 := u8x1 (d11578 v h) b321 (neg2 b69) (neg2 b376) b48 b16 (neg2 b66) (neg2 b575)
  have b6 : ¬ v 6 := u11x0 (d11582 v h) b317 b109 b5 (neg2 b19) b444 b24 (neg2 b69) (neg2 b376) b336 (neg2 b575)
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b543 : ¬ v 543 := u3x0 h.g31.c2713 (neg2 b377) b6
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b183 : v 183 := u6x3 (d9836 v h) b79 (neg2 b72) b184 b182 b6
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b14 : v 14 := u2x1 h.g11.c942 (neg2 b183)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b443 : ¬ v 443 := u3x0 h.g26.c2297 (neg2 b381) b23
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b413 : v 413 := u5x3 (d10421 v h) (neg2 b66) b16 b414 b411
  have b281 : ¬ v 281 := u6x0 (d10140 v h) b4 b546 b544 b543 (neg2 b85)
  exact u2x2 h.g24.c2182 (neg2 b413) b281

theorem d11584 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 335 ∨ v 8 ∨ ¬ v 20 ∨ v 6 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 19 ∨ ¬ v 377 ∨ ¬ v 18 ∨ ¬ v 376 := by
  apply Classical.byContradiction
  intro rejected
  have b413 : v 413 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b546 : ¬ v 546 := u3x0 h.g31.c2738 (neg2 b335) b6
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b422 : ¬ v 422 := u2x0 h.g25.c2217 (neg2 b335)
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  have b293 : ¬ v 293 := u3x1 h.g24.c2185 (neg2 b413) b8
  have b544 : v 544 := u6x3 (d10140 v h) (neg2 b281) b4 b546 b543 (neg2 b85)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b60 : ¬ v 60 := u3x1 h.g31.c2721 (neg2 b544) b4
  have b62 : ¬ v 62 := u3x1 h.g31.c2723 (neg2 b544) b8
  have b421 : v 421 := u5x4 (d9904 v h) b60 (neg2 b377) b6 b422
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b27 : v 27 := u5x3 (d9956 v h) b62 (neg2 b377) b490 b489
  have b43 : v 43 := u2x1 h.g25.c2215 (neg2 b421)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b44 : ¬ v 44 := u4x3 h.g4.c378 (neg2 b19) (neg2 b20) (neg2 b43)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b425 : ¬ v 425 := u2x0 h.g25.c2226 b44
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  exact u2x2 h.g25.c2228 (neg2 b426) (neg2 b341)

theorem d11585 (v : Nat → Prop) (h : Inputs v) : v 443 ∨ v 317 ∨ v 8 ∨ ¬ v 20 ∨ v 6 ∨ ¬ v 85 ∨ v 4 ∨ ¬ v 102 ∨ ¬ v 173 ∨ ¬ v 19 ∨ ¬ v 377 ∨ ¬ v 2 ∨ v 444 ∨ v 24 ∨ v 445 ∨ ¬ v 18 ∨ ¬ v 376 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : ¬ v 443 := fun z => rejected (Or.inl z)
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : ¬ v 6 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b414 : ¬ v 414 := u3x0 h.g25.c2192 (neg2 b335) b6
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b413 : ¬ v 413 := u11x0 (d11584 v h) (neg2 b335) b8 (neg2 b20) b6 (neg2 b85) b4 (neg2 b19) (neg2 b377) (neg2 b18) (neg2 b376)
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b33 : ¬ v 33 := u4x2 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b34)
  exact u8x8 (d10561 v h) (neg2 b20) (neg2 b2) (neg2 b18) (neg2 b378) (neg2 b173) (neg2 b612) b33 (neg2 b34)

theorem d11586 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ ¬ v 20 ∨ v 237 ∨ ¬ v 38 ∨ v 168 ∨ v 207 ∨ v 239 ∨ v 169 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : ¬ v 94 := fun z => rejected (Or.inl z)
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b168 : ¬ v 168 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b208 : ¬ v 208 := u2x0 h.g12.c1043 b94
  have b238 : ¬ v 238 := u2x0 h.g13.c1134 b94
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b52 : v 52 := u6x2 (d9876 v h) b80 (neg2 b77) b238 b237 b239
  have b50 : ¬ v 50 := u4x2 h.g4.c401 (neg2 b18) (neg2 b20) (neg2 b52)
  have b54 : ¬ v 54 := u4x3 h.g6.c552 (neg2 b36) (neg2 b38) (neg2 b52)
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d11587 (v : Nat → Prop) (h : Inputs v) : v 208 ∨ ¬ v 27 ∨ ¬ v 20 ∨ ¬ v 38 ∨ v 258 ∨ v 243 ∨ v 207 ∨ ¬ v 19 ∨ v 259 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b208 : ¬ v 208 := fun z => rejected (Or.inl z)
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b207 : ¬ v 207 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b36 : v 36 := u4x0 (d10313 v h) b208 b207 b206
  have b101 : v 101 := u4x0 (d10309 v h) b208 b207 b206
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b21 : ¬ v 21 := u4x1 h.g3.c323 (neg2 b19) (neg2 b27) (neg2 b29)
  exact u6x6 (d9888 v h) b81 (neg2 b73) b259 b21 b257 b258

theorem d11588 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 27 ∨ ¬ v 94 ∨ v 411 ∨ ¬ v 20 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 38 ∨ v 4 ∨ ¬ v 102 ∨ v 258 ∨ ¬ v 19 ∨ v 259 ∨ ¬ v 376 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b27 : v 27 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b258 : ¬ v 258 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b259 : ¬ v 259 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b579 : ¬ v 579 := u3x0 h.g35.c3091 (neg2 b376) b26
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b330 : ¬ v 330 := u2x0 h.g19.c1714 (neg2 b66)
  have b282 : ¬ v 282 := u2x0 h.g15.c1342 (neg2 b66)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b22 : ¬ v 22 := u4x1 h.g4.c356 (neg2 b20) (neg2 b36) (neg2 b38)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b334 : ¬ v 334 := u3x0 h.g19.c1748 (neg2 b102) b34
  have b286 : ¬ v 286 := u3x0 h.g15.c1376 (neg2 b102) b34
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c323 (neg2 b19) (neg2 b21) (neg2 b27)
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b63 : ¬ v 63 := u5x0 (d10426 v h) b10 b414 b413 b411
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b580 : ¬ v 580 := u3x0 h.g35.c3100 (neg2 b60) b26
  exact u9x9 (d5713 v h) b507 (neg2 b94) b579 b475 b580 b476 b63 b28 b29

theorem d11589 (v : Nat → Prop) (h : Inputs v) : v 92 ∨ v 4 ∨ ¬ v 377 ∨ v 239 ∨ v 169 ∨ ¬ v 2 ∨ v 24 ∨ ¬ v 69 ∨ ¬ v 376 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b92 : ¬ v 92 := fun z => rejected (Or.inl z)
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inl z))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b169 : ¬ v 169 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b207 : ¬ v 207 := u2x1 h.g41.c3847 (neg2 b173)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b342 : ¬ v 342 := u2x0 h.g20.c1804 (neg2 b66)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b94 : v 94 := u10x0 (d11586 v h) (neg2 b20) b237 (neg2 b38) b168 b207 b239 b169 (neg2 b18) (neg2 b575)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b26 : ¬ v 26 := u4x2 h.g3.c316 (neg2 b18) (neg2 b19) (neg2 b27)
  have b25 : ¬ v 25 := u4x2 h.g3.c310 (neg2 b17) (neg2 b19) (neg2 b27)
  have b28 : ¬ v 28 := u4x3 h.g3.c322 (neg2 b19) (neg2 b20) (neg2 b27)
  have b475 : ¬ v 475 := u3x0 h.g27.c2419 (neg2 b376) b26
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b208 : v 208 := u10x0 (d11587 v h) (neg2 b27) (neg2 b20) (neg2 b38) b258 b243 b207 (neg2 b19) b259 (neg2 b575)
  have b36 : ¬ v 36 := u16x0 (d11588 v h) (neg2 b27) (neg2 b94) b411 (neg2 b20) (neg2 b3) (neg2 b85) (neg2 b38) b4 (neg2 b102) b258 (neg2 b19) b259 (neg2 b376) (neg2 b66) (neg2 b575)
  have b346 : ¬ v 346 := u3x0 h.g21.c1838 (neg2 b102) b36
  have b298 : ¬ v 298 := u3x0 h.g17.c1466 (neg2 b102) b36
  have b341 : ¬ v 341 := u7x4 (d10086 v h) b7 (neg2 b84) b342 b343 b345 b346
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b62 : v 62 := u4x0 (d9756 v h) b25 b481 b482
  have b443 : v 443 := u5x1 (d7213 v h) (neg2 b476) (neg2 b208) b444 (neg2 b173)
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b23 : v 23 := u3x2 h.g26.c2297 (neg2 b443) (neg2 b381)
  have b13 : ¬ v 13 := u5x3 (d5499 v h) (neg2 b443) (neg2 b381) (neg2 b376) (neg2 b2)
  have b31 : ¬ v 31 := u4x3 h.g3.c325 (neg2 b19) (neg2 b23) (neg2 b27)
  exact u8x8 (d7648 v h) b580 b7 (neg2 b84) b25 b31 b13 (neg2 b94) b1

theorem d11590 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ ¬ v 2 ∨ v 24 ∨ ¬ v 15 ∨ ¬ v 69 ∨ ¬ v 376 ∨ v 48 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b56 : ¬ v 56 := fun z => rejected (Or.inl z)
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b473 : ¬ v 473 := u2x0 h.g27.c2396 b48
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b169 : ¬ v 169 := u2x0 h.g10.c863 b56
  have b239 : ¬ v 239 := u2x0 h.g13.c1139 b56
  have b474 : ¬ v 474 := u2x0 h.g27.c2399 b56
  have b377 : v 377 := u5x1 (d9951 v h) (neg2 b66) b24 b473 b474
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b172 : ¬ v 172 := u3x0 h.g10.c899 (neg2 b84) b5
  have b173 : v 173 := u3x2 (d10334 v h) (neg2 b75) b172
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b16 : v 16 := u9x0 (d11583 v h) b5 (neg2 b377) b24 (neg2 b69) (neg2 b376) b48 (neg2 b66) (neg2 b575)
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b92 : v 92 := u11x0 (d11589 v h) b4 (neg2 b377) b239 b169 (neg2 b2) b24 (neg2 b69) (neg2 b376) (neg2 b66) (neg2 b575)
  have b6 : v 6 := u3x0 (d9463 v h) (neg2 b92) (neg2 b69)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b339 : ¬ v 339 := u4x0 (d11567 v h) (neg2 b138) (neg2 b173) (neg2 b18)
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b340 : v 340 := u7x2 (d10079 v h) b5 (neg2 b84) b337 (neg2 b335) b339 b336
  have b98 : ¬ v 98 := u3x1 h.g20.c1789 (neg2 b340) b5
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b33 : ¬ v 33 := u4x2 h.g4.c338 (neg2 b17) (neg2 b19) (neg2 b35)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b12 : v 12 := u2x1 h.g7.c649 (neg2 b107)
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  exact u4x4 h.g2.c240 (neg2 b6) (neg2 b12) (neg2 b35) (neg2 b38)

theorem d11591 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 16 ∨ v 5 ∨ ¬ v 19 ∨ ¬ v 38 ∨ ¬ v 173 ∨ ¬ v 56 ∨ v 444 ∨ ¬ v 69 ∨ v 445 ∨ v 336 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b5 : ¬ v 5 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b108 : ¬ v 108 := u2x0 h.g7.c650 b91
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b3 : ¬ v 3 := u4x0 h.g2.c170 (neg2 b6) (neg2 b17) (neg2 b19)
  have b51 : ¬ v 51 := u4x2 h.g3.c298 (neg2 b6) (neg2 b16) (neg2 b56)
  have b411 : ¬ v 411 := u2x0 (d8448 v h) b3
  have b85 : ¬ v 85 := u3x1 h.g7.c623 (neg2 b69) b3
  have b97 : ¬ v 97 := u3x1 h.g10.c911 (neg2 b173) b51
  have b137 : ¬ v 137 := u2x0 h.g8.c760 b85
  have b339 : ¬ v 339 := u2x0 h.g20.c1781 b97
  have b138 : v 138 := u3x2 (d10443 v h) (neg2 b69) b137
  have b443 : ¬ v 443 := u3x1 (d10454 v h) b411 (neg2 b138)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b340 : v 340 := u7x2 (d10079 v h) b5 (neg2 b84) b337 (neg2 b335) b339 b336
  have b98 : ¬ v 98 := u3x1 h.g20.c1789 (neg2 b340) b5
  have b35 : v 35 := u3x2 h.g20.c1793 (neg2 b340) (neg2 b102)
  have b109 : ¬ v 109 := u2x0 h.g7.c653 b98
  have b12 : ¬ v 12 := u4x1 h.g2.c240 (neg2 b6) (neg2 b35) (neg2 b38)
  have b107 : v 107 := u6x5 (d9784 v h) b58 (neg2 b72) b109 b108 b3
  exact u2x2 h.g7.c649 (neg2 b107) b12

theorem d11592 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 137 ∨ ¬ v 69 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b89 : v 89 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b41 : v 41 := u3x2 h.g7.c627 (neg2 b69) (neg2 b89)
  have b42 : v 42 := u3x2 h.g8.c765 (neg2 b137) (neg2 b89)
  exact u4x4 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41) (neg2 b42)

theorem d11593 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 21 ∨ v 317 ∨ v 7 ∨ v 610 ∨ ¬ v 20 ∨ v 90 ∨ v 243 ∨ v 486 ∨ v 607 ∨ ¬ v 84 ∨ ¬ v 376 ∨ v 588 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b239 : v 239 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b610 : ¬ v 610 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b243 : ¬ v 243 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b607 : ¬ v 607 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b294 : ¬ v 294 := u2x0 h.g16.c1432 (neg2 b66)
  have b360 : ¬ v 360 := u2x0 h.g22.c1940 (neg2 b66)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b104 : ¬ v 104 := u2x1 h.g13.c1138 (neg2 b239)
  have b101 : v 101 := u2x1 h.g13.c1137 (neg2 b239)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b29 : v 29 := u4x1 (d10462 v h) (neg2 b101) b243 b242
  have b359 : ¬ v 359 := u5x2 (d10105 v h) b90 b364 b361 b360
  have b96 : ¬ v 96 := u4x1 (d10223 v h) b359 b587 b588
  have b297 : ¬ v 297 := u2x0 h.g16.c1454 b96
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b62 : ¬ v 62 := u3x1 h.g38.c3399 (neg2 b608) b28
  have b293 : ¬ v 293 := u7x4 (d10030 v h) b7 (neg2 b84) b298 b295 b297 b294
  have b485 : v 485 := u5x2 (d9952 v h) b62 (neg2 b376) b26 b486
  exact u2x2 h.g28.c2465 (neg2 b485) b293

theorem d11594 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 38 ∨ ¬ v 173 ∨ ¬ v 2 ∨ v 24 ∨ ¬ v 15 ∨ ¬ v 69 ∨ ¬ v 376 ∨ v 48 ∨ ¬ v 66 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b38 : v 38 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b48 : ¬ v 48 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b56 : v 56 := u9x0 (d11590 v h) (neg2 b2) b24 (neg2 b15) (neg2 b69) (neg2 b376) b48 (neg2 b66) (neg2 b575)
  have b50 : ¬ v 50 := u4x2 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b56)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b18 : v 18 := u3x2 h.g34.c3050 (neg2 b575) (neg2 b376)
  have b588 : ¬ v 588 := u3x0 h.g36.c3187 (neg2 b66) b48
  have b366 : ¬ v 366 := u2x0 h.g22.c1986 (neg2 b66)
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b318 : ¬ v 318 := u2x0 h.g18.c1614 (neg2 b66)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b16 : v 16 := u9x0 (d11583 v h) b5 (neg2 b377) b24 (neg2 b69) (neg2 b376) b48 (neg2 b66) (neg2 b575)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b4 : ¬ v 4 := u4x2 h.g0.c13 (neg2 b2) (neg2 b15) (neg2 b16)
  have b6 : ¬ v 6 := u12x0 (d11591 v h) (neg2 b16) b5 (neg2 b19) (neg2 b38) (neg2 b173) (neg2 b56) b444 (neg2 b69) b445 b336 (neg2 b575)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b138 : ¬ v 138 := u2x0 h.g9.c767 b92
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b443 : v 443 := u18x0 (d11585 v h) b317 b8 (neg2 b20) b6 (neg2 b85) b4 (neg2 b102) (neg2 b173) (neg2 b19) (neg2 b377) (neg2 b2) b444 b24 b445 (neg2 b18) (neg2 b376) (neg2 b17)
  have b23 : v 23 := u3x2 h.g26.c2297 (neg2 b443) (neg2 b381)
  have b13 : ¬ v 13 := u5x3 (d5499 v h) (neg2 b443) (neg2 b381) (neg2 b376) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b100 : v 100 := u2x1 h.g10.c929 (neg2 b179)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b21 : v 21 := u5x1 (d10006 v h) (neg2 b100) b243 b242 b241
  have b239 : ¬ v 239 := u15x0 (d11593 v h) (neg2 b21) b317 b7 b610 (neg2 b20) b90 b243 b486 b607 (neg2 b84) (neg2 b376) b588 (neg2 b66) (neg2 b575)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  exact u11x11 (d11589 v h) b92 b4 (neg2 b377) b239 b169 (neg2 b2) b24 (neg2 b69) (neg2 b376) (neg2 b66) (neg2 b575)

theorem d11595 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ v 614 ∨ ¬ v 335 ∨ ¬ v 61 ∨ ¬ v 20 ∨ ¬ v 173 ∨ v 317 ∨ v 1 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 18 ∨ v 81 := by
  apply Classical.byContradiction
  intro rejected
  have b19 : v 19 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b36 : ¬ v 36 := u4x3 h.g4.c350 (neg2 b19) (neg2 b20) (neg2 b35)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  exact u3x3 h.g39.c3440 (neg2 b612) (neg2 b62) b36

theorem d11596 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ ¬ v 612 ∨ v 339 ∨ ¬ v 335 ∨ ¬ v 61 ∨ v 336 ∨ v 7 ∨ v 317 ∨ v 1 ∨ ¬ v 84 ∨ v 619 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b5 : ¬ v 5 := fun z => rejected (Or.inl z)
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b373 : ¬ v 373 := u3x0 h.g23.c2050 (neg2 b61) b5
  have b540 : ¬ v 540 := u3x0 h.g31.c2681 (neg2 b61) b5
  have b375 : ¬ v 375 := u3x0 h.g23.c2066 (neg2 b335) b5
  have b542 : ¬ v 542 := u3x0 h.g31.c2697 (neg2 b335) b5
  have b340 : v 340 := u7x2 (d10079 v h) b5 (neg2 b84) b337 (neg2 b335) b339 b336
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b104 : v 104 := u2x1 h.g20.c1788 (neg2 b340)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b620 : v 620 := u4x2 (d10287 v h) b317 (neg2 b104) b619
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b51 : v 51 := u3x2 h.g39.c3522 (neg2 b620) (neg2 b61)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b36 : v 36 := u3x2 h.g39.c3440 (neg2 b612) (neg2 b62)
  have b52 : v 52 := u3x2 h.g39.c3523 (neg2 b620) (neg2 b62)
  exact u4x4 h.g6.c546 (neg2 b35) (neg2 b36) (neg2 b51) (neg2 b52)

theorem d11597 (v : Nat → Prop) (h : Inputs v) : v 542 ∨ v 508 ∨ ¬ v 379 ∨ v 33 ∨ v 373 ∨ v 540 ∨ v 9 ∨ v 1 ∨ ¬ v 84 ∨ v 539 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : ¬ v 542 := fun z => rejected (Or.inl z)
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b33 : ¬ v 33 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b374 : ¬ v 374 := u2x0 h.g23.c2056 b275
  have b509 : ¬ v 509 := u2x0 h.g29.c2560 b299
  have b375 : v 375 := u5x3 (d10306 v h) b9 (neg2 b379) b374 b373
  have b323 : ¬ v 323 := u4x0 (d10463 v h) b33 b509 b508
  exact u2x2 h.g23.c2064 (neg2 b375) b323

theorem d11598 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 9 ∨ ¬ v 21 ∨ ¬ v 612 ∨ v 7 ∨ ¬ v 20 ∨ v 1 ∨ ¬ v 84 ∨ v 507 ∨ v 539 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b7 : ¬ v 7 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b36 : v 36 := u3x2 h.g39.c3440 (neg2 b612) (neg2 b62)
  have b540 : ¬ v 540 := u3x0 h.g31.c2682 (neg2 b62) b7
  have b373 : ¬ v 373 := u3x0 h.g23.c2051 (neg2 b62) b7
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b542 : v 542 := u10x0 (d11597 v h) b508 (neg2 b379) b33 b373 b540 b9 b1 (neg2 b84) b539
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11599 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ v 508 ∨ ¬ v 379 ∨ v 373 ∨ v 9 ∨ v 1 ∨ v 507 := by
  apply Classical.byContradiction
  intro rejected
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b347 : ¬ v 347 := u3x1 h.g31.c2699 (neg2 b542) b9
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b299 : ¬ v 299 := u5x3 (d10590 v h) b9 b375 b373 (neg2 b379)
  exact u2x2 h.g29.c2560 (neg2 b509) b299

theorem d11600 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 5 ∨ v 339 ∨ ¬ v 56 ∨ ¬ v 335 ∨ ¬ v 61 ∨ v 336 ∨ v 317 ∨ ¬ v 2 ∨ ¬ v 137 ∨ v 619 ∨ v 337 := by
  apply Classical.byContradiction
  intro rejected
  have b15 : v 15 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b339 : ¬ v 339 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b336 : ¬ v 336 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b337 : ¬ v 337 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b50 : ¬ v 50 := u4x2 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b56)
  have b51 : ¬ v 51 := u4x2 h.g1.c158 (neg2 b5) (neg2 b15) (neg2 b56)
  have b90 : ¬ v 90 := u3x1 h.g8.c766 (neg2 b137) b50
  have b620 : ¬ v 620 := u3x0 h.g39.c3522 (neg2 b61) b51
  have b340 : v 340 := u6x1 (d10077 v h) b90 b337 (neg2 b335) b339 b336
  have b104 : ¬ v 104 := u4x1 (d10287 v h) b317 b620 b619
  exact u2x2 h.g20.c1788 (neg2 b340) b104

theorem d11601 (v : Nat → Prop) (h : Inputs v) : v 243 ∨ v 614 ∨ ¬ v 56 ∨ ¬ v 335 ∨ ¬ v 61 ∨ v 24 ∨ ¬ v 173 ∨ v 317 ∨ ¬ v 69 ∨ ¬ v 137 ∨ v 619 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : ¬ v 243 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b619 : ¬ v 619 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b19 : ¬ v 19 := u12x0 (d11595 v h) b614 (neg2 b335) (neg2 b61) (neg2 b20) (neg2 b173) b317 b1 (neg2 b2) (neg2 b84) (neg2 b18) b81
  have b339 : ¬ v 339 := u3x0 h.g20.c1784 (neg2 b93) b19
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b336 : ¬ v 336 := u2x0 h.g20.c1759 (neg2 b66)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b337 : ¬ v 337 := u2x0 h.g20.c1766 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b612 : v 612 := u4x2 (d10271 v h) b317 b614 (neg2 b102)
  have b35 : v 35 := u3x2 h.g39.c3439 (neg2 b612) (neg2 b61)
  have b5 : v 5 := u12x0 (d11596 v h) (neg2 b612) b339 (neg2 b335) (neg2 b61) b336 b7 b317 b1 (neg2 b84) b619 b337
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b88 : ¬ v 88 := u3x1 h.g8.c764 (neg2 b137) b34
  have b257 : ¬ v 257 := u2x0 h.g14.c1227 b88
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b99 : ¬ v 99 := u5x0 (d10005 v h) b10 b243 b242 b241
  have b154 : ¬ v 154 := u2x0 h.g9.c819 b99
  have b15 : ¬ v 15 := u12x0 (d11600 v h) (neg2 b5) b339 (neg2 b56) (neg2 b335) (neg2 b61) b336 b317 (neg2 b2) (neg2 b137) b619 b337
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b95 : v 95 := u2x1 h.g13.c1202 (neg2 b248)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b30 : ¬ v 30 := u4x1 h.g5.c436 (neg2 b27) (neg2 b35) (neg2 b38)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  exact u2x2 h.g9.c815 (neg2 b152) b30

theorem d11602 (v : Nat → Prop) (h : Inputs v) : v 377 ∨ v 24 ∨ ¬ v 173 ∨ v 317 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 376 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b377 : ¬ v 377 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b348 : ¬ v 348 := u2x0 h.g21.c1849 (neg2 b66)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b473 : ¬ v 473 := u2x0 h.g27.c2394 b287
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b619 : ¬ v 619 := u4x0 (d11461 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b206 : ¬ v 206 := u2x0 h.g11.c1028 b80
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b443 : ¬ v 443 := u2x0 h.g26.c2284 b377
  have b474 : v 474 := u5x4 (d9951 v h) (neg2 b66) b377 b24 b473
  have b365 : ¬ v 365 := u5x1 (d10349 v h) b24 b445 b443 b444
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b56 : v 56 := u2x1 h.g27.c2399 (neg2 b474)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b243 : v 243 := u13x0 (d11601 v h) b614 (neg2 b56) (neg2 b335) (neg2 b61) b24 (neg2 b173) b317 (neg2 b69) (neg2 b137) b619 (neg2 b18) (neg2 b575)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b208 : v 208 := u4x1 (d10312 v h) (neg2 b243) b207 b206
  have b21 : v 21 := u3x2 h.g13.c1184 (neg2 b243) (neg2 b93)
  have b509 : ¬ v 509 := u6x4 (d10353 v h) b445 b443 b444 (neg2 b243) (neg2 b173)
  have b508 : ¬ v 508 := u5x3 (d10492 v h) b443 b444 (neg2 b243) (neg2 b173)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b123 : ¬ v 123 := u2x0 h.g8.c693 (neg2 b95)
  have b36 : v 36 := u3x0 (d10756 v h) (neg2 b95) (neg2 b173)
  have b94 : v 94 := u2x1 h.g12.c1043 (neg2 b208)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b118 : ¬ v 118 := u2x0 h.g8.c679 (neg2 b94)
  have b29 : v 29 := u3x2 h.g13.c1185 (neg2 b243) (neg2 b94)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b352 : v 352 := u7x2 (d10092 v h) b9 (neg2 b84) (neg2 b347) b349 b351 b348
  have b98 : ¬ v 98 := u3x1 h.g21.c1879 (neg2 b352) b9
  have b99 : ¬ v 99 := u3x1 h.g21.c1880 (neg2 b352) b10
  have b119 : ¬ v 119 := u2x0 h.g8.c681 b98
  have b124 : ¬ v 124 := u2x0 h.g8.c695 b98
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b117 : v 117 := u6x3 (d9793 v h) b58 (neg2 b74) b119 b25 b118
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b30 : v 30 := u2x1 h.g7.c677 (neg2 b117)
  exact u5x5 (d9406 v h) (neg2 b173) (neg2 b30) (neg2 b38) (neg2 b95) (neg2 b94)

theorem d11603 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ ¬ v 173 ∨ v 317 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 376 ∨ ¬ v 18 ∨ ¬ v 575 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b575 : v 575 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b17 : v 17 := u2x1 (d8423 v h) (neg2 b575)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b182 : ¬ v 182 := u2x0 h.g10.c938 (neg2 b85)
  have b287 : ¬ v 287 := u3x0 (d11561 v h) (neg2 b376) (neg2 b575)
  have b445 : ¬ v 445 := u2x0 h.g26.c2308 b287
  have b81 : ¬ v 81 := u2x1 h.g34.c3046 (neg2 b575)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b242 : ¬ v 242 := u2x0 (d10692 v h) (neg2 b75)
  have b83 : ¬ v 83 := u2x1 h.g34.c3048 (neg2 b575)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b241 : ¬ v 241 := u2x0 h.g13.c1166 b81
  have b79 : ¬ v 79 := u2x1 h.g34.c3044 (neg2 b575)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g34.c3042 (neg2 b575)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g34.c3043 (neg2 b575)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g34.c3047 (neg2 b575)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b381 : v 381 := u2x1 h.g34.c3041 (neg2 b575)
  have b80 : ¬ v 80 := u2x1 h.g34.c3045 (neg2 b575)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b382 : ¬ v 382 := u3x1 h.g35.c3055 (neg2 b575) b24
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b444 : ¬ v 444 := u3x0 h.g26.c2307 (neg2 b66) b24
  have b377 : v 377 := u9x0 (d11602 v h) b24 (neg2 b173) b317 (neg2 b69) (neg2 b137) (neg2 b376) (neg2 b18) (neg2 b575)
  have b19 : v 19 := u3x2 h.g34.c3051 (neg2 b575) (neg2 b377)
  have b5 : ¬ v 5 := u4x1 h.g0.c36 (neg2 b2) (neg2 b18) (neg2 b19)
  have b243 : ¬ v 243 := u3x0 (d11414 v h) (neg2 b19) (neg2 b173)
  have b6 : ¬ v 6 := u4x1 h.g2.c170 (neg2 b3) (neg2 b17) (neg2 b19)
  have b91 : ¬ v 91 := u3x1 h.g10.c906 (neg2 b173) b5
  have b102 : v 102 := u4x0 (d10000 v h) b243 b242 b241
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b128 : ¬ v 128 := u2x0 h.g8.c706 b91
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b443 : v 443 := u18x0 (d11585 v h) b317 b8 (neg2 b20) b6 (neg2 b85) b4 (neg2 b102) (neg2 b173) (neg2 b19) (neg2 b377) (neg2 b2) b444 b24 b445 (neg2 b18) (neg2 b376) (neg2 b17)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b168 : ¬ v 168 := u2x0 h.g10.c858 b92
  have b38 : v 38 := u7x0 (d11410 v h) b158 b159 b124 b123 (neg2 b18) (neg2 b575)
  have b23 : v 23 := u3x2 h.g26.c2297 (neg2 b443) (neg2 b381)
  have b13 : ¬ v 13 := u5x3 (d5499 v h) (neg2 b443) (neg2 b381) (neg2 b376) (neg2 b2)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b183 : ¬ v 183 := u2x0 h.g11.c942 b14
  have b179 : v 179 := u6x2 (d9832 v h) b79 (neg2 b57) b177 b5 b178
  have b184 : v 184 := u6x2 (d9836 v h) b79 (neg2 b72) b183 b182 b6
  have b15 : v 15 := u2x1 h.g10.c931 (neg2 b179)
  have b98 : ¬ v 98 := u2x1 h.g10.c930 (neg2 b179)
  have b16 : v 16 := u2x1 h.g11.c945 (neg2 b184)
  have b99 : ¬ v 99 := u2x1 h.g11.c944 (neg2 b184)
  have b48 : v 48 := u11x8 (d11594 v h) (neg2 b377) (neg2 b38) (neg2 b173) (neg2 b2) b24 (neg2 b15) (neg2 b69) (neg2 b376) (neg2 b66) (neg2 b575)
  have b129 : ¬ v 129 := u2x0 h.g8.c709 b98
  have b41 : ¬ v 41 := u4x2 h.g3.c259 (neg2 b3) (neg2 b16) (neg2 b48)
  have b169 : ¬ v 169 := u2x0 h.g10.c861 b99
  have b127 : v 127 := u6x2 (d9800 v h) b58 (neg2 b76) b128 b129 b41
  have b239 : v 239 := u11x3 (d11589 v h) b92 b4 (neg2 b377) b169 (neg2 b2) b24 (neg2 b69) (neg2 b376) (neg2 b66) (neg2 b575)
  have b46 : v 46 := u2x1 h.g8.c705 (neg2 b127)
  have b56 : v 56 := u2x1 h.g13.c1139 (neg2 b239)
  have b50 : ¬ v 50 := u4x2 h.g1.c153 (neg2 b2) (neg2 b15) (neg2 b56)
  have b54 : ¬ v 54 := u4x2 h.g6.c587 (neg2 b46) (neg2 b48) (neg2 b56)
  have b167 : v 167 := u6x4 (d9828 v h) b78 (neg2 b77) b168 b169 b50
  exact u2x2 h.g10.c857 (neg2 b167) b54

theorem d11607 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 66 ∨ v 411 ∨ v 16 ∨ v 543 ∨ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b66 : v 66 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b16 : ¬ v 16 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b544 : ¬ v 544 := u3x0 h.g31.c2726 (neg2 b66) b16
  have b413 : v 413 := u5x2 (d10994 v h) b16 (neg2 b66) b411 (neg2 b365)
  have b546 : ¬ v 546 := u3x0 h.g31.c2742 (neg2 b365) b16
  have b281 : v 281 := u2x1 h.g24.c2182 (neg2 b413)
  exact u6x6 (d10140 v h) (neg2 b281) b4 b546 b544 b543 (neg2 b85)

theorem d11611 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b90 : v 90 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b50 : v 50 := u3x2 h.g8.c766 (neg2 b137) (neg2 b90)
  exact u4x4 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49) (neg2 b50)

theorem d11615 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 56 ∨ ¬ v 173 ∨ ¬ v 369 := by
  apply Classical.byContradiction
  intro rejected
  have b94 : v 94 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b56 : v 56 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b369 : v 369 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b97 : v 97 := u2x1 h.g22.c2008 (neg2 b369)
  have b51 : v 51 := u3x2 h.g10.c911 (neg2 b173) (neg2 b97)
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b32 : v 32 := u3x2 h.g22.c2012 (neg2 b369) (neg2 b94)
  exact u4x4 h.g5.c494 (neg2 b27) (neg2 b32) (neg2 b51) (neg2 b56)

theorem d11618 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ ¬ v 8 ∨ v 15 ∨ ¬ v 443 ∨ ¬ v 2 ∨ v 247 ∨ v 177 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : ¬ v 13 := fun z => rejected (Or.inl z)
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b15 : ¬ v 15 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b177 : ¬ v 177 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b179 : ¬ v 179 := u2x0 h.g10.c931 b15
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b178 : ¬ v 178 := u2x0 h.g10.c928 b13
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b5 : v 5 := u6x4 (d9832 v h) b79 (neg2 b57) b179 b177 b178
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  exact u5x5 (d6091 v h) (neg2 b9) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)

theorem d11622 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 376 ∨ v 373 ∨ v 374 ∨ v 375 ∨ ¬ v 443 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b381 : v 381 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b13 : v 13 := u5x0 (d10302 v h) (neg2 b381) b374 b375 b373
  exact u5x5 (d5499 v h) (neg2 b443) (neg2 b381) (neg2 b376) (neg2 b13) (neg2 b2)

theorem d11623 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ v 219 ∨ v 228 ∨ v 381 ∨ v 262 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 172 ∨ ¬ v 443 ∨ v 227 ∨ v 222 ∨ ¬ v 2 ∨ v 212 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b13 : v 13 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b228 : ¬ v 228 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b218 : ¬ v 218 := u2x0 h.g12.c1080 b14
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b8 : v 8 := u6x4 (d9860 v h) b80 (neg2 b72) b218 b219 b217
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b24 : v 24 := u2x1 h.g12.c1097 (neg2 b224)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b21 : ¬ v 21 := u4x1 (d10459 v h) b381 (neg2 b24) (neg2 b172)
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b213 : v 213 := u6x3 (d9856 v h) b80 (neg2 b57) b7 b212 b214
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b94 : v 94 := u2x1 h.g12.c1064 (neg2 b213)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b27 : v 27 := u9x5 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) (neg2 b2) (neg2 b3) (neg2 b36)
  exact u4x4 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b27) (neg2 b29)

theorem d11625 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 24 ∨ v 219 ∨ ¬ v 411 ∨ ¬ v 95 ∨ v 262 ∨ v 257 ∨ v 374 ∨ v 375 ∨ ¬ v 65 ∨ v 13 ∨ ¬ v 443 ∨ v 227 ∨ v 222 ∨ ¬ v 2 ∨ v 90 ∨ ¬ v 3 ∨ ¬ v 84 ∨ v 217 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b24 : ¬ v 24 := fun z => rejected (Or.inr (Or.inl z))
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b217 : ¬ v 217 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b158 : ¬ v 158 := u2x0 h.g9.c831 (neg2 b95)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b1 : ¬ v 1 := u4x0 h.g0.c29 (neg2 b2) (neg2 b17) (neg2 b18)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b153 : ¬ v 153 := u2x0 h.g9.c817 (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b102 : v 102 := u2x1 h.g13.c1205 (neg2 b249)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b26 : ¬ v 26 := u4x2 h.g3.c318 (neg2 b18) (neg2 b21) (neg2 b29)
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b29)
  have b34 : ¬ v 34 := u4x2 h.g4.c345 (neg2 b18) (neg2 b20) (neg2 b36)
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b580 : ¬ v 580 := u3x0 h.g35.c3102 (neg2 b62) b28
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b31 : v 31 := u8x4 (d7648 v h) b580 b7 (neg2 b84) b25 b13 (neg2 b94) b1
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b347 : ¬ v 347 := u6x2 (d10091 v h) b90 b352 b349 b351 b348
  have b299 : ¬ v 299 := u7x2 (d10036 v h) b9 (neg2 b84) b301 b300 b303 b304
  have b39 : ¬ v 39 := u4x3 h.g5.c446 (neg2 b30) (neg2 b31) (neg2 b38)
  have b534 : ¬ v 534 := u2x0 h.g30.c2638 b347
  have b533 : ¬ v 533 := u2x0 h.g30.c2635 b299
  exact u5x5 (d9995 v h) (neg2 b65) b379 b39 b534 b533

theorem d11626 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 219 ∨ ¬ v 411 ∨ v 262 ∨ v 257 ∨ ¬ v 6 ∨ v 374 ∨ v 375 ∨ ¬ v 65 ∨ v 13 ∨ ¬ v 443 ∨ v 227 ∨ v 222 ∨ ¬ v 2 ∨ v 90 ∨ ¬ v 3 ∨ ¬ v 84 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b95 : v 95 := u12x0 (d4296 v h) (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b8 : v 8 := u21x0 (d11625 v h) b24 b219 (neg2 b411) (neg2 b95) b262 b257 b374 b375 (neg2 b65) b13 (neg2 b443) b227 b222 (neg2 b2) b90 (neg2 b3) (neg2 b84) b217 (neg2 b17) (neg2 b18)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b15 : v 15 := u8x2 (d11618 v h) b13 (neg2 b8) (neg2 b443) (neg2 b2) b247 b177 (neg2 b3)
  have b7 : ¬ v 7 := u4x1 h.g0.c14 (neg2 b5) (neg2 b6) (neg2 b8)
  have b9 : ¬ v 9 := u5x0 (d6091 v h) (neg2 b8) (neg2 b2) (neg2 b5) (neg2 b3)
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b16 : ¬ v 16 := u4x3 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6)
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b23 : v 23 := u2x1 h.g12.c1094 (neg2 b223)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b102 : v 102 := u2x1 h.g13.c1205 (neg2 b249)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b10 : v 10 := u6x3 (d9884 v h) b81 (neg2 b72) b254 b252 b253
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  exact u9x9 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3) (neg2 b36)

theorem d11627 (v : Nat → Prop) (h : Inputs v) : v 219 ∨ ¬ v 411 ∨ v 262 ∨ ¬ v 172 ∨ v 374 ∨ v 375 ∨ v 507 ∨ v 381 ∨ v 13 ∨ ¬ v 443 ∨ v 227 ∨ v 222 ∨ ¬ v 2 ∨ v 90 ∨ ¬ v 3 ∨ ¬ v 84 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : ¬ v 219 := fun z => rejected (Or.inl z)
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b262 : ¬ v 262 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b227 : ¬ v 227 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b95 : v 95 := u12x0 (d4296 v h) (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b24 : v 24 := u20x0 (d11626 v h) b219 (neg2 b411) b262 b257 (neg2 b6) b374 b375 (neg2 b65) b13 (neg2 b443) b227 b222 (neg2 b2) b90 (neg2 b3) (neg2 b84) (neg2 b85) (neg2 b17) (neg2 b18)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b21 : ¬ v 21 := u4x1 (d10459 v h) b381 (neg2 b24) (neg2 b172)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b382 : ¬ v 382 := u5x1 (d10308 v h) b15 b374 b375 b373
  have b8 : ¬ v 8 := u8x1 (d11618 v h) b13 b15 (neg2 b443) (neg2 b2) b247 b177 (neg2 b3)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b66 : v 66 := u2x1 h.g37.c3247 b382
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b23 : ¬ v 23 := u4x3 h.g2.c174 (neg2 b3) (neg2 b14) (neg2 b17)
  have b188 : ¬ v 188 := u2x0 h.g11.c955 (neg2 b94)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b100 : ¬ v 100 := u2x1 h.g12.c1096 (neg2 b224)
  have b102 : v 102 := u2x1 h.g14.c1233 (neg2 b259)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b194 : ¬ v 194 := u2x0 h.g11.c971 b100
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b293 : ¬ v 293 := u7x4 (d10031 v h) b20 (neg2 b86) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b508 : v 508 := u12x1 (d6903 v h) (neg2 b95) b304 b352 b21 b349 b301 (neg2 b86) b348 b300 b507 b37
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b505 : ¬ v 505 := u2x0 h.g29.c2520 b293
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b40 : v 40 := u3x2 h.g29.c2559 (neg2 b508) (neg2 b66)
  have b32 : v 32 := u5x2 (d9975 v h) (neg2 b66) b378 b505 b506
  exact u4x4 h.g5.c447 (neg2 b30) (neg2 b32) (neg2 b38) (neg2 b40)

theorem d11628 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 374 ∨ v 375 ∨ v 507 ∨ v 381 ∨ v 13 ∨ ¬ v 443 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b507 : ¬ v 507 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b348 : ¬ v 348 := u2x0 h.g21.c1848 (neg2 b65)
  have b342 : ¬ v 342 := u2x0 h.g20.c1803 (neg2 b65)
  have b300 : ¬ v 300 := u2x0 h.g17.c1476 (neg2 b65)
  have b294 : ¬ v 294 := u2x0 h.g16.c1431 (neg2 b65)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b343 : ¬ v 343 := u2x0 h.g20.c1811 b83
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b295 : ¬ v 295 := u2x0 h.g16.c1439 b82
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b6 : v 6 := u3x2 h.g10.c900 (neg2 b172) (neg2 b85)
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b95 : v 95 := u12x0 (d4296 v h) (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b193 : ¬ v 193 := u2x0 h.g11.c969 (neg2 b95)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b219 : v 219 := u19x0 (d11627 v h) (neg2 b411) b262 (neg2 b172) b374 b375 b507 b381 b13 (neg2 b443) b227 b222 (neg2 b2) b90 (neg2 b3) (neg2 b84) (neg2 b85) (neg2 b17) (neg2 b18)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b189 : ¬ v 189 := u2x0 h.g11.c958 (neg2 b101)
  have b264 : ¬ v 264 := u2x0 h.g14.c1248 (neg2 b101)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b15 : ¬ v 15 := u4x1 h.g0.c18 (neg2 b5) (neg2 b6) (neg2 b16)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b8 : ¬ v 8 := u8x1 (d11618 v h) b13 b15 (neg2 b443) (neg2 b2) b247 b177 (neg2 b3)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b475 : ¬ v 475 := u2x0 h.g27.c2410 b378
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b223 : v 223 := u6x3 (d9864 v h) b80 (neg2 b73) b224 b20 b222
  have b93 : ¬ v 93 := u2x1 h.g14.c1231 (neg2 b258)
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b94 : v 94 := u2x1 h.g12.c1092 (neg2 b223)
  have b188 : ¬ v 188 := u2x0 h.g11.c954 b93
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b263 : ¬ v 263 := u2x0 h.g14.c1245 (neg2 b94)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b29 : v 29 := u6x4 (d9893 v h) b81 (neg2 b74) b264 b262 b263
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b28 : ¬ v 28 := u4x2 h.g0.c75 (neg2 b7) (neg2 b9) (neg2 b29)
  have b102 : v 102 := u2x1 h.g14.c1219 (neg2 b254)
  have b187 : v 187 := u6x4 (d9841 v h) b79 (neg2 b74) b189 b188 b27
  have b297 : ¬ v 297 := u3x0 h.g16.c1458 (neg2 b94) b28
  have b345 : ¬ v 345 := u3x0 h.g20.c1830 (neg2 b94) b28
  have b346 : ¬ v 346 := u3x0 h.g21.c1837 (neg2 b101) b28
  have b298 : ¬ v 298 := u3x0 h.g17.c1465 (neg2 b101) b28
  have b194 : ¬ v 194 := u2x0 h.g11.c972 (neg2 b102)
  have b229 : ¬ v 229 := u2x0 h.g12.c1110 (neg2 b102)
  have b30 : v 30 := u2x1 h.g11.c953 (neg2 b187)
  have b293 : ¬ v 293 := u7x4 (d10031 v h) b20 (neg2 b86) b298 b295 b297 b294
  have b341 : ¬ v 341 := u7x4 (d10088 v h) b8 (neg2 b85) b342 b343 b345 b346
  have b36 : v 36 := u6x2 (d9868 v h) b80 (neg2 b75) b229 b227 b228
  have b11 : ¬ v 11 := u4x1 h.g0.c79 (neg2 b9) (neg2 b29) (neg2 b30)
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b37 : ¬ v 37 := u4x3 h.g1.c103 (neg2 b7) (neg2 b9) (neg2 b36)
  have b35 : ¬ v 35 := u4x2 h.g1.c98 (neg2 b5) (neg2 b7) (neg2 b36)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b476 : v 476 := u4x2 (d10359 v h) b341 b477 b475
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b192 : v 192 := u6x5 (d9844 v h) b79 (neg2 b75) b193 b194 b35
  have b64 : v 64 := u2x1 h.g30.c2653 b380
  have b508 : v 508 := u12x1 (d6903 v h) (neg2 b95) b304 b352 b21 b349 b301 (neg2 b86) b348 b300 b507 b37
  have b38 : v 38 := u2x1 h.g11.c967 (neg2 b192)
  have b39 : v 39 := u3x2 h.g29.c2558 (neg2 b508) (neg2 b65)
  exact u5x5 (d4324 v h) (neg2 b476) (neg2 b64) (neg2 b38) (neg2 b39) (neg2 b65)

theorem d11629 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 93 ∨ v 374 ∨ v 375 ∨ v 373 ∨ v 366 ∨ v 318 ∨ v 213 ∨ ¬ v 443 ∨ v 222 ∨ ¬ v 2 ∨ v 90 ∨ ¬ v 3 ∨ v 89 ∨ ¬ v 69 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b219 : v 219 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b93 : v 93 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b366 : ¬ v 366 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b318 : ¬ v 318 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b258 : ¬ v 258 := u2x0 h.g14.c1231 (neg2 b93)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b101 : v 101 := u2x1 h.g12.c1081 (neg2 b219)
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b154 : ¬ v 154 := u2x0 h.g9.c820 (neg2 b101)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b15 : v 15 := u2x1 h.g12.c1069 (neg2 b214)
  have b28 : v 28 := u3x2 h.g38.c3399 (neg2 b608) (neg2 b62)
  have b6 : ¬ v 6 := u4x2 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b16)
  have b26 : ¬ v 26 := u4x2 h.g3.c317 (neg2 b18) (neg2 b20) (neg2 b28)
  have b92 : ¬ v 92 := u3x1 (d9463 v h) b6 (neg2 b69)
  have b153 : ¬ v 153 := u2x0 h.g9.c816 b92
  have b152 : v 152 := u6x4 (d9817 v h) b78 (neg2 b74) b154 b153 b26
  have b30 : v 30 := u2x1 h.g9.c815 (neg2 b152)
  have b22 : ¬ v 22 := u4x1 h.g3.c328 (neg2 b20) (neg2 b28) (neg2 b30)
  have b257 : ¬ v 257 := u2x0 h.g14.c1229 b22
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b29 : ¬ v 29 := u4x3 h.g3.c327 (neg2 b20) (neg2 b21) (neg2 b28)
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b63 : ¬ v 63 := u3x1 h.g38.c3400 (neg2 b608) b29
  exact u2x2 h.g29.c2527 b379 b63

theorem d11630 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 219 ∨ ¬ v 173 ∨ v 374 ∨ v 375 ∨ v 373 ∨ ¬ v 65 ∨ v 213 ∨ ¬ v 443 ∨ v 222 ∨ ¬ v 2 ∨ v 212 ∨ v 90 ∨ ¬ v 3 ∨ v 89 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : ¬ v 24 := fun z => rejected (Or.inl z)
  have b219 : ¬ v 219 := fun z => rejected (Or.inr (Or.inl z))
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b373 : ¬ v 373 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b213 : ¬ v 213 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b212 : ¬ v 212 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b330 : ¬ v 330 := u3x0 h.g19.c1716 (neg2 b72) b4
  have b282 : ¬ v 282 := u3x0 h.g15.c1344 (neg2 b72) b4
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b367 : ¬ v 367 := u2x0 h.g22.c1993 b83
  have b331 : ¬ v 331 := u2x0 h.g19.c1721 b83
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b283 : ¬ v 283 := u2x0 h.g15.c1349 b82
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  have b369 : ¬ v 369 := u3x0 h.g22.c2011 (neg2 b93) b24
  have b321 : ¬ v 321 := u3x0 h.g18.c1639 (neg2 b93) b24
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b607 : ¬ v 607 := u2x0 h.g38.c3379 b382
  have b365 : ¬ v 365 := u5x1 (d10112 v h) b90 b367 b366 b369
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b610 : ¬ v 610 := u2x0 h.g38.c3411 b365
  have b378 : ¬ v 378 := u5x1 (d10305 v h) b7 b374 b375 b373
  have b214 : v 214 := u6x5 (d9856 v h) b80 (neg2 b57) b7 b213 b212
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b101 : v 101 := u2x1 h.g12.c1067 (neg2 b214)
  have b14 : v 14 := u2x1 h.g12.c1080 (neg2 b218)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b608 : v 608 := u5x2 (d10263 v h) b317 b610 (neg2 b101) b607
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b31 : v 31 := u3x2 h.g38.c3402 (neg2 b608) (neg2 b65)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b6 : ¬ v 6 := u4x0 h.g2.c213 (neg2 b14) (neg2 b27) (neg2 b31)
  have b334 : ¬ v 334 := u3x0 h.g19.c1747 (neg2 b101) b26
  have b286 : ¬ v 286 := u3x0 h.g15.c1375 (neg2 b101) b26
  have b285 : ¬ v 285 := u3x0 h.g15.c1368 (neg2 b94) b26
  have b333 : ¬ v 333 := u3x0 h.g19.c1740 (neg2 b94) b26
  have b411 : ¬ v 411 := u3x0 h.g24.c2167 (neg2 b377) b6
  have b281 : ¬ v 281 := u7x2 (d10015 v h) b4 (neg2 b85) b286 b283 b282 b285
  have b329 : ¬ v 329 := u7x4 (d10071 v h) b4 (neg2 b85) b334 b331 b333 b330
  have b413 : ¬ v 413 := u2x0 h.g24.c2182 b281
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u5x5 (d10422 v h) (neg2 b62) b8 b414 b413 b411

theorem d11631 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 374 ∨ v 375 ∨ ¬ v 65 ∨ v 13 ∨ ¬ v 443 ∨ v 242 ∨ v 222 ∨ ¬ v 2 ∨ v 90 ∨ v 89 ∨ ¬ v 69 ∨ ¬ v 85 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b173 : v 173 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inl z))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b65 : v 65 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b242 : ¬ v 242 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b222 : ¬ v 222 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b90 : ¬ v 90 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b377 : v 377 := u2x1 h.g26.c2284 (neg2 b443)
  have b373 : ¬ v 373 := u3x0 h.g23.c2054 (neg2 b65) b13
  have b5 : v 5 := u5x0 (d10304 v h) (neg2 b377) b374 b375 b373
  have b366 : ¬ v 366 := u2x0 h.g22.c1985 (neg2 b65)
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b248 : ¬ v 248 := u2x0 h.g13.c1204 b13
  have b213 : ¬ v 213 := u2x0 h.g12.c1066 b13
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b177 : ¬ v 177 := u2x0 h.g10.c924 (neg2 b84)
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b217 : ¬ v 217 := u2x0 h.g12.c1076 (neg2 b85)
  have b93 : v 93 := u2x1 h.g10.c905 (neg2 b173)
  have b223 : ¬ v 223 := u2x0 h.g12.c1093 (neg2 b93)
  have b219 : ¬ v 219 := u17x0 (d11629 v h) (neg2 b93) b374 b375 b373 b366 b318 b213 (neg2 b443) b222 (neg2 b2) b90 (neg2 b3) b89 (neg2 b69) (neg2 b17) (neg2 b18)
  have b24 : v 24 := u18x0 (d11630 v h) b219 (neg2 b173) b374 b375 b373 (neg2 b65) b213 (neg2 b443) b222 (neg2 b2) b212 b90 (neg2 b3) b89 (neg2 b85) (neg2 b17) (neg2 b18)
  have b15 : ¬ v 15 := u4x1 h.g0.c41 (neg2 b2) (neg2 b18) (neg2 b24)
  have b249 : ¬ v 249 := u2x0 h.g13.c1207 b15
  have b214 : ¬ v 214 := u2x0 h.g12.c1069 b15
  have b8 : ¬ v 8 := u8x1 (d11618 v h) b13 b15 (neg2 b443) (neg2 b2) b247 b177 (neg2 b3)
  have b9 : v 9 := u6x4 (d9880 v h) b81 (neg2 b57) b248 b249 b247
  have b7 : v 7 := u6x2 (d9856 v h) b80 (neg2 b57) b213 b212 b214
  have b218 : v 218 := u6x2 (d9860 v h) b80 (neg2 b72) b219 b8 b217
  have b243 : ¬ v 243 := u4x0 (d4744 v h) (neg2 b5) (neg2 b9) (neg2 b173)
  have b20 : ¬ v 20 := u4x3 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18)
  have b94 : v 94 := u2x1 h.g12.c1078 (neg2 b218)
  have b224 : v 224 := u6x2 (d9864 v h) b80 (neg2 b73) b223 b20 b222
  have b27 : v 27 := u3x2 h.g10.c908 (neg2 b173) (neg2 b94)
  have b101 : v 101 := u2x1 h.g12.c1095 (neg2 b224)
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  exact u4x4 (d10462 v h) (neg2 b101) b29 b243 b242

theorem d11632 (v : Nat → Prop) (h : Inputs v) : v 374 ∨ v 375 ∨ v 381 ∨ v 13 ∨ ¬ v 443 ∨ ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 17 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b374 : ¬ v 374 := fun z => rejected (Or.inl z)
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inl z))
  have b381 : ¬ v 381 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b13 : ¬ v 13 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b75 : v 75 := u2x0 h.g13.c1141 b81
  have b206 : ¬ v 206 := u2x1 h.g41.c3758 (neg2 b137)
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b207 : ¬ v 207 := u2x0 h.g12.c1036 b87
  have b242 : ¬ v 242 := u3x0 (d10442 v h) b207 b206
  have b222 : ¬ v 222 := u2x0 h.g12.c1089 b87
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 h.g8.c761 (neg2 b137) (neg2 b84)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b173 : ¬ v 173 := u15x0 (d11631 v h) b374 b375 (neg2 b65) b13 (neg2 b443) b242 b222 (neg2 b2) b90 b89 (neg2 b69) (neg2 b85) (neg2 b17) (neg2 b18)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  have b507 : v 507 := u11x3 (d11628 v h) (neg2 b172) b374 b375 b381 b13 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b376 : ¬ v 376 := u4x2 (d11452 v h) (neg2 b507) (neg2 b18) (neg2 b17)
  exact u2x2 h.g24.c2158 (neg2 b411) b376

theorem d11633 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ ¬ v 576 ∨ ¬ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : ¬ v 22 := fun z => rejected (Or.inl z)
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b380 : ¬ v 380 := u3x1 h.g26.c2296 (neg2 b443) b22
  have b64 : ¬ v 64 := u3x1 h.g35.c3063 (neg2 b576) b22
  exact u2x2 h.g30.c2653 b380 b64

theorem d11634 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 380 ∨ ¬ v 22 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b33 : v 33 := u2x1 (d8437 v h) (neg2 b507)
  have b38 : v 38 := u3x2 h.g29.c2548 (neg2 b507) (neg2 b380)
  exact u4x4 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33) (neg2 b38)

theorem d11635 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 576 ∨ ¬ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b379 : ¬ v 379 := u3x1 h.g26.c2295 (neg2 b443) b21
  have b63 : ¬ v 63 := u3x1 h.g35.c3062 (neg2 b576) b21
  exact u2x2 h.g29.c2527 b379 b63

theorem d11636 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 248 ∨ ¬ v 443 ∨ ¬ v 2 ∨ v 247 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b576 : v 576 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b248 : ¬ v 248 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b57 : v 57 := u2x0 h.g6.c589 b58
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b21 : v 21 := u3x0 (d11635 v h) (neg2 b576) (neg2 b443)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b24 : ¬ v 24 := u4x3 h.g0.c41 (neg2 b2) (neg2 b15) (neg2 b18)
  have b382 : ¬ v 382 := u3x1 h.g26.c2298 (neg2 b443) b24
  have b66 : ¬ v 66 := u3x1 h.g35.c3064 (neg2 b576) b24
  exact u2x2 h.g37.c3247 b382 b66

theorem d11645 (v : Nat → Prop) (h : Inputs v) : v 55 ∨ v 239 ∨ v 237 ∨ v 272 ∨ v 274 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 443 := by
  apply Classical.byContradiction
  intro rejected
  have b55 : ¬ v 55 := fun z => rejected (Or.inl z)
  have b239 : ¬ v 239 := fun z => rejected (Or.inr (Or.inl z))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b238 : ¬ v 238 := u2x0 h.g13.c1136 b55
  have b273 : ¬ v 273 := u2x0 h.g14.c1274 b55
  have b52 : v 52 := u6x2 (d9876 v h) b80 (neg2 b77) b238 b237 b239
  have b53 : v 53 := u6x4 (d9900 v h) b81 (neg2 b77) b273 b272 b274
  exact u4x4 h.g4.c411 (neg2 b20) (neg2 b21) (neg2 b52) (neg2 b53)

theorem d11647 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 20 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b96 : v 96 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b208 : v 208 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b45 : v 45 := u3x2 h.g13.c1186 (neg2 b243) (neg2 b96)
  have b44 : v 44 := u3x2 h.g12.c1048 (neg2 b208) (neg2 b96)
  exact u4x4 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44) (neg2 b45)

theorem d11648 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 317 ∨ ¬ v 14 ∨ ¬ v 47 ∨ ¬ v 3 ∨ v 272 ∨ v 237 ∨ v 25 ∨ ¬ v 443 ∨ ¬ v 44 ∨ v 274 ∨ ¬ v 20 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b104 : v 104 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b317 : ¬ v 317 := fun z => rejected (Or.inr (Or.inl z))
  have b14 : v 14 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b47 : v 47 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b272 : ¬ v 272 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b237 : ¬ v 237 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b25 : ¬ v 25 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b481 : ¬ v 481 := u2x0 h.g28.c2456 b41
  have b239 : ¬ v 239 := u2x0 h.g13.c1138 (neg2 b104)
  have b55 : v 55 := u8x0 (d11645 v h) b239 b237 b272 b274 (neg2 b20) (neg2 b21) (neg2 b443)
  have b49 : ¬ v 49 := u4x2 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b55)
  have b52 : ¬ v 52 := u4x2 h.g6.c581 (neg2 b44) (neg2 b47) (neg2 b55)
  have b619 : ¬ v 619 := u2x0 (d8447 v h) b49
  have b482 : ¬ v 482 := u2x0 h.g28.c2459 b49
  have b620 : v 620 := u4x2 (d10287 v h) b317 (neg2 b104) b619
  have b62 : v 62 := u4x0 (d9756 v h) b25 b481 b482
  exact u3x3 h.g39.c3523 (neg2 b620) (neg2 b62) b52

theorem d11649 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 44 ∨ v 138 ∨ v 321 ∨ ¬ v 36 ∨ ¬ v 29 ∨ ¬ v 95 ∨ v 274 ∨ v 269 ∨ v 254 ∨ ¬ v 20 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b44 : v 44 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b138 : ¬ v 138 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b321 : ¬ v 321 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b36 : v 36 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b274 : ¬ v 274 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b269 : ¬ v 269 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b254 : ¬ v 254 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b45 : ¬ v 45 := u4x3 h.g4.c383 (neg2 b20) (neg2 b21) (neg2 b44)
  have b70 : ¬ v 70 := u2x0 (d9091 v h) b138
  have b37 : ¬ v 37 := u4x3 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b36)
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b17 : v 17 := u2x0 (d8425 v h) (neg2 b443)
  have b82 : ¬ v 82 := u2x1 h.g26.c2290 (neg2 b443)
  have b78 : ¬ v 78 := u2x1 h.g26.c2286 (neg2 b443)
  have b58 : ¬ v 58 := u2x1 h.g26.c2285 (neg2 b443)
  have b79 : ¬ v 79 := u2x1 h.g26.c2287 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b83 : ¬ v 83 := u2x1 h.g26.c2291 (neg2 b443)
  have b74 : v 74 := u2x0 h.g11.c1003 b80
  have b25 : ¬ v 25 := u4x2 h.g3.c312 (neg2 b17) (neg2 b21) (neg2 b29)
  have b33 : ¬ v 33 := u4x2 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b36)
  have b41 : ¬ v 41 := u4x2 h.g4.c367 (neg2 b17) (neg2 b20) (neg2 b44)
  have b76 : v 76 := u2x0 h.g14.c1279 b82
  have b319 : ¬ v 319 := u2x0 h.g18.c1621 b82
  have b72 : v 72 := u2x0 h.g8.c727 b78
  have b68 : ¬ v 68 := u2x0 h.g7.c614 b58
  have b73 : v 73 := u2x0 h.g10.c865 b79
  have b77 : v 77 := u2x0 h.g18.c1651 b83
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b361 : ¬ v 361 := u2x0 h.g22.c1947 b83
  have b69 : v 69 := u5x3 (d10405 v h) (neg2 b74) b25 b68 b70
  have b87 : ¬ v 87 := u3x1 h.g7.c625 (neg2 b69) b25
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b89 : ¬ v 89 := u3x1 h.g7.c627 (neg2 b69) b41
  have b348 : ¬ v 348 := u3x0 h.g21.c1855 (neg2 b76) b45
  have b88 : ¬ v 88 := u3x1 h.g7.c626 (neg2 b69) b33
  have b137 : v 137 := u3x1 (d10443 v h) (neg2 b69) b138
  have b237 : ¬ v 237 := u2x0 h.g13.c1131 b87
  have b252 : ¬ v 252 := u2x0 h.g14.c1213 b88
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b272 : ¬ v 272 := u2x0 h.g14.c1269 b88
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b268 : v 268 := u6x2 (d9896 v h) b81 (neg2 b76) b267 b45 b269
  have b3 : v 3 := u3x2 h.g7.c623 (neg2 b69) (neg2 b85)
  have b47 : v 47 := u2x1 h.g14.c1260 (neg2 b268)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b23 : ¬ v 23 := u4x1 h.g4.c385 (neg2 b20) (neg2 b44) (neg2 b47)
  have b39 : ¬ v 39 := u4x1 h.g6.c525 (neg2 b36) (neg2 b44) (neg2 b47)
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b360 : ¬ v 360 := u3x0 h.g22.c1943 (neg2 b73) b23
  have b381 : ¬ v 381 := u3x1 h.g26.c2297 (neg2 b443) b23
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b318 : ¬ v 318 := u2x0 h.g18.c1613 (neg2 b65)
  have b508 : ¬ v 508 := u3x0 h.g29.c2558 (neg2 b65) b39
  have b317 : ¬ v 317 := u5x1 (d10056 v h) b89 b318 b319 b321
  have b104 : ¬ v 104 := u13x0 (d11648 v h) b317 (neg2 b14) (neg2 b47) (neg2 b3) b272 b237 b25 (neg2 b443) (neg2 b44) b274 (neg2 b20) (neg2 b21)
  have b364 : ¬ v 364 := u2x0 h.g22.c1970 b104
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b347 : ¬ v 347 := u7x3 (d10095 v h) b10 (neg2 b85) b352 b349 b351 b348
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b509 : v 509 := u4x1 (d10119 v h) b347 b508 b507
  have b63 : v 63 := u4x0 (d9770 v h) b513 b514 b33
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  have b586 : v 586 := u6x2 (d10219 v h) b37 (neg2 b299) (neg2 b95) b584 b583
  have b359 : v 359 := u2x1 h.g36.c3155 (neg2 b586)
  have b90 : v 90 := u5x0 (d10105 v h) b364 (neg2 b359) b361 b360
  have b49 : v 49 := u3x2 h.g7.c628 (neg2 b69) (neg2 b90)
  have b53 : ¬ v 53 := u4x3 h.g4.c396 (neg2 b17) (neg2 b21) (neg2 b49)
  have b55 : ¬ v 55 := u4x3 h.g3.c286 (neg2 b3) (neg2 b14) (neg2 b49)
  have b273 : v 273 := u6x2 (d9900 v h) b81 (neg2 b77) b272 b53 b274
  exact u2x2 h.g14.c1274 (neg2 b273) b55

theorem d11652 (v : Nat → Prop) (h : Inputs v) : v 77 ∨ v 429 ∨ v 430 ∨ v 10 := by
  apply Classical.byContradiction
  intro rejected
  have b77 : ¬ v 77 := fun z => rejected (Or.inl z)
  have b429 : ¬ v 429 := fun z => rejected (Or.inr (Or.inl z))
  have b430 : ¬ v 430 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr z)))
  have b83 : v 83 := u2x1 h.g18.c1651 b77
  have b60 : ¬ v 60 := u2x1 h.g18.c1653 b77
  have b379 : v 379 := u2x0 h.g29.c2534 (neg2 b83)
  exact u5x5 (d9912 v h) b60 (neg2 b379) b10 b430 b429

theorem d11655 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 95 ∨ v 206 ∨ ¬ v 85 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 21 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b36 : ¬ v 36 := u4x2 h.g4.c355 (neg2 b20) (neg2 b21) (neg2 b37)
  have b207 : ¬ v 207 := u3x0 h.g12.c1038 (neg2 b85) b8
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u3x3 h.g12.c1047 (neg2 b208) (neg2 b95) b36

theorem d11656 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 20 ∨ ¬ v 75 ∨ ¬ v 95 ∨ v 206 := by
  apply Classical.byContradiction
  intro rejected
  have b36 : ¬ v 36 := fun z => rejected (Or.inl z)
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b206 : ¬ v 206 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z))))
  have b208 : ¬ v 208 := u3x0 h.g12.c1047 (neg2 b95) b36
  have b173 : ¬ v 173 := u3x2 (d10756 v h) b36 (neg2 b95)
  have b207 : v 207 := u4x2 (d10313 v h) b36 b208 b206
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : ¬ v 86 := u3x1 h.g12.c1039 (neg2 b207) b20
  exact u2x2 h.g10.c898 (neg2 b172) b86

theorem d11657 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 69 ∨ ¬ v 74 ∨ ¬ v 137 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b207 : v 207 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b74 : v 74 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b87 : v 87 := u2x1 h.g12.c1036 (neg2 b207)
  have b173 : ¬ v 173 := u2x0 h.g41.c3847 (neg2 b207)
  have b27 : v 27 := u3x1 (d9049 v h) (neg2 b207) (neg2 b74)
  have b25 : v 25 := u3x2 h.g7.c625 (neg2 b69) (neg2 b87)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  exact u4x4 h.g2.c198 (neg2 b3) (neg2 b6) (neg2 b25) (neg2 b27)

theorem d11670 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 550 ∨ v 578 ∨ v 576 ∨ v 548 ∨ ¬ v 75 ∨ ¬ v 378 ∨ v 20 := by
  apply Classical.byContradiction
  intro rejected
  have b293 : v 293 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b578 : ¬ v 578 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b576 : ¬ v 576 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b378 : v 378 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b547 : ¬ v 547 := u3x0 h.g31.c2755 (neg2 b378) b20
  have b575 : ¬ v 575 := u3x0 h.g34.c3052 (neg2 b378) b20
  have b86 : ¬ v 86 := u6x2 (d10146 v h) (neg2 b293) b20 b548 b547 b550
  have b93 : ¬ v 93 := u6x5 (d10201 v h) (neg2 b293) b20 b576 b578 b575
  have b172 : ¬ v 172 := u2x0 h.g10.c898 b86
  have b173 : ¬ v 173 := u2x0 h.g10.c905 b93
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d11674 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ ¬ v 63 ∨ v 49 ∨ ¬ v 275 ∨ ¬ v 347 ∨ v 348 := by
  apply Classical.byContradiction
  intro rejected
  have b53 : ¬ v 53 := fun z => rejected (Or.inl z)
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b49 : ¬ v 49 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b275 : v 275 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b348 : ¬ v 348 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b349 : ¬ v 349 := u2x0 h.g21.c1857 (neg2 b63)
  have b620 : ¬ v 620 := u3x0 h.g39.c3524 (neg2 b63) b53
  have b592 : ¬ v 592 := u3x0 h.g36.c3227 (neg2 b63) b53
  have b564 : ¬ v 564 := u3x0 h.g33.c2930 (neg2 b63) b53
  have b104 : ¬ v 104 := u4x2 (d10469 v h) b49 (neg2 b275) b620
  have b97 : ¬ v 97 := u4x2 (d10467 v h) b49 (neg2 b275) b592
  have b90 : ¬ v 90 := u4x2 (d10465 v h) b49 (neg2 b275) b564
  have b352 : ¬ v 352 := u2x0 h.g21.c1878 b104
  have b351 : ¬ v 351 := u2x0 h.g21.c1871 b97
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d11680 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 36 ∨ v 20 ∨ v 136 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b243 : v 243 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b36 : ¬ v 36 := fun z => rejected (Or.inr (Or.inl z))
  have b20 : ¬ v 20 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b136 : ¬ v 136 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1144 (neg2 b61)
  have b95 : v 95 := u2x1 h.g13.c1181 (neg2 b243)
  have b138 : ¬ v 138 := u3x1 (d8967 v h) (neg2 b243) (neg2 b61)
  have b206 : v 206 := u5x4 (d11656 v h) b36 b20 (neg2 b75) (neg2 b95)
  have b137 : v 137 := u4x1 (d10383 v h) (neg2 b61) b136 b138
  exact u2x2 h.g41.c3758 (neg2 b137) (neg2 b206)

theorem d11681 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b206 : v 206 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr z))
  have b173 : ¬ v 173 := u2x0 h.g41.c3846 (neg2 b206)
  have b172 : ¬ v 172 := u2x0 h.g41.c3838 (neg2 b206)
  exact u3x3 (d10334 v h) (neg2 b75) b172 b173

theorem d11683 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ v 63 ∨ v 521 ∨ v 517 ∨ ¬ v 82 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b49 : v 49 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inl z))
  have b521 : ¬ v 521 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b517 : ¬ v 517 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b50 : ¬ v 50 := u4x3 h.g4.c393 (neg2 b17) (neg2 b18) (neg2 b49)
  have b51 : ¬ v 51 := u4x3 h.g3.c282 (neg2 b3) (neg2 b6) (neg2 b49)
  have b518 : ¬ v 518 := u2x0 h.g30.c2596 b50
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b35 : v 35 := u5x2 (d9980 v h) b63 (neg2 b377) b522 b521
  exact u4x4 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b34) (neg2 b35)

theorem d11684 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 9 ∨ ¬ v 82 ∨ ¬ v 5 ∨ v 540 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 18 ∨ v 1 ∨ ¬ v 17 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inl z))
  have b82 : v 82 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b1 : ¬ v 1 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2533 (neg2 b82)
  have b377 : v 377 := u2x0 h.g26.c2281 (neg2 b82)
  have b376 : v 376 := u2x0 h.g24.c2155 (neg2 b82)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b398 : ¬ v 398 := u2x0 h.g24.c2113 (neg2 b347)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b275 : ¬ v 275 := u5x0 (d8416 v h) b542 b1 b540 (neg2 b84)
  have b299 : ¬ v 299 := u6x1 (d10133 v h) b9 b542 b540 b539 (neg2 b84)
  have b397 : ¬ v 397 := u2x0 h.g23.c2109 b275
  have b513 : ¬ v 513 := u2x0 h.g29.c2580 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b63 : ¬ v 63 := u5x0 (d9721 v h) (neg2 b379) b9 b397 b398
  have b49 : ¬ v 49 := u11x0 (d11683 v h) b63 b521 b517 (neg2 b82) (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b514 : ¬ v 514 := u2x0 h.g29.c2585 b49
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b522 : v 522 := u5x3 (d9981 v h) (neg2 b61) (neg2 b377) b35 b521
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

theorem d11685 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 59 ∨ ¬ v 61 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b33 : v 33 := u3x2 h.g29.c2553 (neg2 b508) (neg2 b59)
  have b35 : v 35 := u3x2 h.g29.c2555 (neg2 b508) (neg2 b61)
  exact u4x4 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33) (neg2 b35)

theorem d11688 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 548 ∨ ¬ v 347 ∨ ¬ v 299 ∨ ¬ v 86 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b548 : ¬ v 548 := fun z => rejected (Or.inr (Or.inl z))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b547 : v 547 := u6x5 (d4225 v h) b21 (neg2 b86) b548 (neg2 b347) (neg2 b299)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b379 : ¬ v 379 := u3x1 h.g32.c2756 (neg2 b547) b21
  have b63 : ¬ v 63 := u5x0 (d9939 v h) b377 b21 b461 b462
  exact u2x2 h.g29.c2527 b379 b63

theorem d11689 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ ¬ v 347 ∨ ¬ v 299 ∨ v 540 ∨ v 539 ∨ ¬ v 84 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : ¬ v 9 := fun z => rejected (Or.inl z)
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  exact u6x6 (d10133 v h) b9 (neg2 b299) b542 b540 b539 (neg2 b84)

theorem d11690 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 299 ∨ v 540 ∨ v 539 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 18 ∨ ¬ v 86 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b462 : ¬ v 462 := u2x0 h.g27.c2365 (neg2 b347)
  have b9 : v 9 := u6x0 (d11689 v h) (neg2 b347) (neg2 b299) b540 b539 (neg2 b84)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b548 : v 548 := u6x1 (d11688 v h) b21 (neg2 b347) (neg2 b299) (neg2 b86) b19
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b61 : ¬ v 61 := u3x1 h.g32.c2763 (neg2 b548) b19
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  exact u5x5 (d9936 v h) b61 (neg2 b379) b21 b461 b462

theorem d11692 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 293 ∨ v 486 ∨ v 490 ∨ ¬ v 379 ∨ ¬ v 377 ∨ v 10 ∨ v 8 ∨ ¬ v 9 ∨ ¬ v 299 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 85 ∨ ¬ v 2 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : ¬ v 62 := fun z => rejected (Or.inl z)
  have b293 : ¬ v 293 := fun z => rejected (Or.inr (Or.inl z))
  have b486 : ¬ v 486 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b490 : ¬ v 490 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b377 : v 377 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b489 : ¬ v 489 := u2x0 h.g28.c2476 b293
  have b485 : ¬ v 485 := u2x0 h.g28.c2465 b293
  have b477 : ¬ v 477 := u2x0 h.g28.c2434 b293
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b27 : v 27 := u5x3 (d9956 v h) b62 (neg2 b377) b490 b489
  have b29 : ¬ v 29 := u4x3 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b27)
  have b26 : ¬ v 26 := u4x2 h.g0.c64 (neg2 b2) (neg2 b5) (neg2 b27)
  have b475 : ¬ v 475 := u3x0 h.g27.c2421 (neg2 b379) b29
  have b376 : ¬ v 376 := u5x1 (d9952 v h) b62 b485 b26 b486
  have b341 : v 341 := u4x0 (d10359 v h) b477 b476 b475
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b546 : ¬ v 546 := u3x0 h.g31.c2739 (neg2 b341) b8
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d11693 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 379 ∨ v 10 ∨ v 8 ∨ ¬ v 299 ∨ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b62 : v 62 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b414 : v 414 := u5x2 (d10422 v h) (neg2 b62) b8 b413 b411
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u3x3 h.g31.c2737 (neg2 b546) (neg2 b329) b4

theorem d11694 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 411 ∨ v 443 ∨ ¬ v 64 ∨ v 444 ∨ v 413 ∨ v 445 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b64 : v 64 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : ¬ v 444 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b445 : ¬ v 445 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  exact u5x5 (d10419 v h) (neg2 b64) b12 b414 b413 b411

theorem d11695 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 61 ∨ v 10 ∨ v 21 ∨ ¬ v 9 ∨ ¬ v 299 ∨ ¬ v 5 ∨ v 4 ∨ v 540 ∨ v 539 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 84 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b548 : v 548 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : ¬ v 61 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b540 : ¬ v 540 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b539 : ¬ v 539 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b84 : v 84 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b444 : ¬ v 444 := u2x0 h.g26.c2299 b61
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b461 : ¬ v 461 := u2x0 h.g27.c2362 (neg2 b299)
  have b64 : v 64 := u2x1 h.g32.c2759 (neg2 b548)
  have b63 : ¬ v 63 := u3x1 h.g32.c2765 (neg2 b548) b21
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b462 : v 462 := u5x4 (d9936 v h) b61 (neg2 b379) b21 b461
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b53 : v 53 := u2x1 h.g27.c2366 (neg2 b462)
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b50 : ¬ v 50 := u4x2 h.g1.c150 (neg2 b2) (neg2 b9) (neg2 b53)
  have b486 : ¬ v 486 := u2x0 h.g28.c2470 b50
  have b62 : ¬ v 62 := u7x0 (d11693 v h) (neg2 b379) b10 b8 (neg2 b299) b4 (neg2 b85)
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b293 : v 293 := u14x1 (d11692 v h) b62 b486 b490 (neg2 b379) (neg2 b377) b10 b8 (neg2 b9) (neg2 b299) (neg2 b5) b4 (neg2 b85) (neg2 b2)
  have b425 : ¬ v 425 := u2x0 h.g25.c2225 (neg2 b293)
  have b546 : ¬ v 546 := u10x0 (d11694 v h) b411 b443 (neg2 b64) b444 b413 b445 b4 (neg2 b3) (neg2 b17)
  have b544 : v 544 := u6x3 (d10139 v h) b10 (neg2 b299) b546 b543 (neg2 b85)
  have b60 : ¬ v 60 := u3x1 h.g31.c2721 (neg2 b544) b4
  have b414 : v 414 := u4x1 (d10417 v h) b60 b413 b411
  have b426 : v 426 := u5x3 (d9908 v h) b60 (neg2 b378) b8 b425
  have b52 : v 52 := u2x1 h.g25.c2229 (neg2 b426)
  have b7 : ¬ v 7 := u4x0 h.g1.c159 (neg2 b9) (neg2 b52) (neg2 b53)
  have b542 : v 542 := u6x2 (d10128 v h) b7 (neg2 b293) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b12 : v 12 := u3x2 h.g25.c2195 (neg2 b414) (neg2 b353)
  exact u4x4 h.g2.c173 (neg2 b3) (neg2 b12) (neg2 b17) (neg2 b22)

theorem d11696 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 413 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b262 : ¬ v 262 := u2x0 h.g14.c1241 b88
  have b87 : ¬ v 87 := u5x0 (d6976 v h) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b18)
  have b227 : ¬ v 227 := u2x0 h.g12.c1103 b87
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b212 : ¬ v 212 := u2x0 h.g12.c1062 (neg2 b84)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b375 : ¬ v 375 := u4x2 h.g40.c3601 (neg2 b69) (neg2 b172) (neg2 b443)
  have b374 : ¬ v 374 := u4x2 h.g40.c3600 (neg2 b69) (neg2 b172) (neg2 b443)
  have b373 : ¬ v 373 := u4x2 h.g40.c3599 (neg2 b69) (neg2 b172) (neg2 b443)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b95 : v 95 := u12x0 (d4296 v h) (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b228 : ¬ v 228 := u2x0 h.g12.c1107 (neg2 b95)
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b219 : v 219 := u17x1 (d11623 v h) (neg2 b13) b228 b381 b262 (neg2 b5) (neg2 b6) (neg2 b172) (neg2 b443) b227 b222 (neg2 b2) b212 (neg2 b3) (neg2 b85) (neg2 b17) (neg2 b18)
  have b259 : v 259 := u6x2 (d9888 v h) b81 (neg2 b73) b21 b257 b258
  have b16 : v 16 := u2x1 h.g12.c1083 (neg2 b219)
  have b24 : v 24 := u2x1 h.g14.c1235 (neg2 b259)
  exact u4x4 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17) (neg2 b24)

theorem d11697 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 443 ∨ v 10 ∨ v 21 ∨ v 8 ∨ ¬ v 299 ∨ v 4 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 86 ∨ ¬ v 137 ∨ ¬ v 69 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b411 : v 411 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b8 : ¬ v 8 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b373 : ¬ v 373 := u4x2 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b411)
  have b378 : ¬ v 378 := u3x1 h.g24.c2168 (neg2 b411) b8
  have b379 : ¬ v 379 := u3x1 h.g24.c2169 (neg2 b411) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  have b62 : v 62 := u2x1 h.g27.c2401 b378
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b544 : ¬ v 544 := u3x0 h.g31.c2723 (neg2 b62) b8
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b353 : v 353 := u2x1 h.g31.c2735 (neg2 b546)
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  have b547 : v 547 := u6x4 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b550
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b380 : v 380 := u2x1 h.g31.c2744 (neg2 b547)
  exact u7x7 (d11073 v h) b414 b413 b11 (neg2 b137) b373 (neg2 b69) (neg2 b380)

theorem d11698 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 543 ∨ v 411 ∨ v 10 ∨ ¬ v 299 ∨ v 4 ∨ ¬ v 85 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b543 : ¬ v 543 := fun z => rejected (Or.inr (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  exact u3x3 h.g31.c2737 (neg2 b546) (neg2 b329) b4

theorem d11699 (v : Nat → Prop) (h : Inputs v) : v 547 ∨ v 550 ∨ ¬ v 9 ∨ ¬ v 299 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b547 : ¬ v 547 := fun z => rejected (Or.inl z)
  have b550 : ¬ v 550 := fun z => rejected (Or.inr (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b61 : ¬ v 61 := u7x2 (d10842 v h) b173 (neg2 b299) b550 b21 (neg2 b59) b547
  have b548 : v 548 := u6x3 (d10150 v h) b21 (neg2 b299) (neg2 b86) b547 b550
  exact u15x15 (d11695 v h) (neg2 b548) b61 b10 b21 (neg2 b9) (neg2 b299) (neg2 b5) b4 b540 b539 (neg2 b3) (neg2 b85) (neg2 b2) (neg2 b84) (neg2 b17)

theorem d11700 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 9 ∨ ¬ v 299 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b335 : v 335 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b443 : ¬ v 443 := u12x0 (d11696 v h) b413 b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : ¬ v 411 := u13x0 (d11697 v h) b443 b10 b21 b8 (neg2 b299) b4 (neg2 b2) (neg2 b18) (neg2 b86) (neg2 b137) (neg2 b69) b19
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b490 : ¬ v 490 := u2x0 h.g28.c2480 (neg2 b335)
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b547 : v 547 := u6x0 (d11699 v h) b550 (neg2 b9) (neg2 b299) b173 (neg2 b59)
  have b377 : ¬ v 377 := u3x1 h.g31.c2754 (neg2 b547) b19
  have b379 : ¬ v 379 := u3x1 h.g32.c2756 (neg2 b547) b21
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b414 : v 414 := u5x2 (d10426 v h) (neg2 b63) b10 b413 b411
  have b543 : v 543 := u7x1 (d11698 v h) (neg2 b63) b411 b10 (neg2 b299) b4 (neg2 b85)
  have b329 : v 329 := u2x1 h.g24.c2190 (neg2 b414)
  have b341 : ¬ v 341 := u3x1 h.g25.c2193 (neg2 b414) b8
  have b376 : ¬ v 376 := u3x1 h.g31.c2712 (neg2 b543) b4
  have b378 : ¬ v 378 := u3x1 h.g31.c2714 (neg2 b543) b8
  have b486 : ¬ v 486 := u2x0 h.g28.c2469 (neg2 b329)
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b29 : v 29 := u5x4 (d9963 v h) (neg2 b63) b378 b493 b494
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b489 : v 489 := u5x4 (d9959 v h) (neg2 b61) b378 b490 b27
  have b485 : v 485 := u5x2 (d9955 v h) (neg2 b60) b378 b26 b486
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d11702 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 102 ∨ ¬ v 29 ∨ v 341 ∨ ¬ v 550 ∨ v 476 ∨ ¬ v 444 ∨ ¬ v 509 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b476 : ¬ v 476 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b475 : ¬ v 475 := u4x0 (d8660 v h) (neg2 b16) (neg2 b3) (neg2 b382)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b477 : v 477 := u4x1 (d10359 v h) b341 b476 b475
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b32 : v 32 := u3x2 h.g28.c2441 (neg2 b477) (neg2 b317)
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d11703 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 29 ∨ v 341 ∨ ¬ v 546 ∨ ¬ v 550 ∨ v 62 ∨ v 414 ∨ ¬ v 444 ∨ v 411 ∨ v 413 ∨ ¬ v 509 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b341 : ¬ v 341 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b62 : ¬ v 62 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b506 : ¬ v 506 := u2x0 h.g29.c2523 b341
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b16 : ¬ v 16 := u10x0 (d11702 v h) (neg2 b102) (neg2 b29) b341 (neg2 b550) b476 (neg2 b444) (neg2 b509) (neg2 b3) (neg2 b17)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b365 : ¬ v 365 := u3x1 h.g31.c2742 (neg2 b546) b16
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b505 : ¬ v 505 := u2x0 h.g29.c2521 (neg2 b317)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b32 : v 32 := u5x2 (d9972 v h) b62 (neg2 b382) b505 b506
  exact u4x4 h.g5.c445 (neg2 b29) (neg2 b32) (neg2 b37) (neg2 b40)

theorem d11704 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b9 : v 9 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b8 : ¬ v 8 := u5x1 (d6091 v h) (neg2 b9) (neg2 b2) (neg2 b5) (neg2 b3)
  have b21 : ¬ v 21 := u4x3 h.g0.c38 (neg2 b2) (neg2 b9) (neg2 b18)
  have b10 : ¬ v 10 := u4x3 h.g0.c15 (neg2 b5) (neg2 b9) (neg2 b6)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b443 : ¬ v 443 := u12x0 (d11696 v h) b413 b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b411 : ¬ v 411 := u13x0 (d11697 v h) b443 b10 b21 b8 (neg2 b299) b4 (neg2 b2) (neg2 b18) (neg2 b86) (neg2 b137) (neg2 b69) b19
  have b335 : ¬ v 335 := u5x0 (d11700 v h) (neg2 b9) (neg2 b299) b173 (neg2 b59)
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b63 : ¬ v 63 := u3x1 h.g26.c2304 (neg2 b444) b21
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b550 : v 550 := u7x3 (d10842 v h) b173 (neg2 b299) (neg2 b61) b21 (neg2 b59) b547
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b341 : ¬ v 341 := u3x1 h.g31.c2739 (neg2 b546) b8
  have b486 : ¬ v 486 := u2x0 h.g28.c2468 b341
  have b490 : ¬ v 490 := u2x0 h.g28.c2479 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b27 : ¬ v 27 := u4x2 h.g0.c71 (neg2 b5) (neg2 b9) (neg2 b29)
  have b26 : ¬ v 26 := u4x2 h.g0.c66 (neg2 b2) (neg2 b9) (neg2 b29)
  have b102 : ¬ v 102 := u13x0 (d11703 v h) (neg2 b29) b341 (neg2 b546) (neg2 b550) b62 b414 (neg2 b444) b411 b413 (neg2 b509) (neg2 b3) (neg2 b17)
  have b81 : v 81 := u13x1 (d9005 v h) b102 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b489 : v 489 := u5x4 (d9956 v h) b62 (neg2 b377) b490 b27
  have b485 : v 485 := u5x2 (d9953 v h) (neg2 b60) (neg2 b376) b26 b486
  have b43 : v 43 := u2x1 h.g28.c2478 (neg2 b489)
  have b42 : v 42 := u2x1 h.g28.c2467 (neg2 b485)
  exact u4x4 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b42) (neg2 b43)

theorem d11706 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 81 ∨ v 63 ∨ v 347 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b35 : v 35 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  exact u8x8 (d4189 v h) b63 b518 b34 (neg2 b18) b514 b33 (neg2 b17) (neg2 b81)

theorem d11707 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 102 ∨ v 63 ∨ v 21 ∨ v 347 ∨ v 252 ∨ ¬ v 5 ∨ v 247 ∨ v 257 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b102 : ¬ v 102 := fun z => rejected (Or.inr (Or.inl z))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b252 : ¬ v 252 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b247 : ¬ v 247 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b257 : ¬ v 257 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b81 : v 81 := u13x1 (d9005 v h) b102 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b35 : ¬ v 35 := u10x0 (d11706 v h) (neg2 b81) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11708 (v : Nat → Prop) (h : Inputs v) : v 444 ∨ ¬ v 373 ∨ v 443 ∨ v 547 ∨ v 21 ∨ ¬ v 353 ∨ ¬ v 299 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 86 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b444 : ¬ v 444 := fun z => rejected (Or.inl z)
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b547 : ¬ v 547 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b548 : v 548 := u6x3 (d10150 v h) b21 (neg2 b299) (neg2 b86) b547 b550
  have b64 : ¬ v 64 := u3x1 h.g23.c2053 (neg2 b373) b11
  exact u2x2 h.g32.c2759 (neg2 b548) b64

theorem d11709 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 61 ∨ v 63 ∨ v 347 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : v 81 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b61 : v 61 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b63 : ¬ v 63 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b522 : ¬ v 522 := u2x0 h.g30.c2605 b347
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b376 : v 376 := u2x0 h.g24.c2154 (neg2 b81)
  have b35 : ¬ v 35 := u10x0 (d11706 v h) (neg2 b81) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b521 : v 521 := u5x4 (d9981 v h) (neg2 b61) (neg2 b377) b35 b522
  have b43 : v 43 := u2x1 h.g30.c2604 (neg2 b521)
  have b42 : ¬ v 42 := u4x2 h.g1.c120 (neg2 b2) (neg2 b5) (neg2 b43)
  have b41 : ¬ v 41 := u4x2 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b43)
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b34 : v 34 := u5x2 (d9976 v h) b63 (neg2 b376) b517 b518
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11710 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ v 355 ∨ ¬ v 33 ∨ ¬ v 102 ∨ v 78 ∨ ¬ v 353 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b355 : ¬ v 355 := fun z => rejected (Or.inr (Or.inl z))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b353 : v 353 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b354 : ¬ v 354 := u2x0 h.g21.c1887 (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b157 : ¬ v 157 := u2x0 h.g9.c829 b38
  have b358 : ¬ v 358 := u3x0 h.g22.c1929 (neg2 b102) b38
  have b158 : v 158 := u6x2 (d9820 v h) b78 (neg2 b75) b159 b157 b34
  have b92 : ¬ v 92 := u6x1 (d10104 v h) b12 b354 b355 (neg2 b353) b358
  exact u2x2 h.g9.c830 (neg2 b158) b92

theorem d11711 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 414 ∨ ¬ v 546 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 550 ∨ v 413 ∨ ¬ v 444 ∨ v 411 ∨ ¬ v 509 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : ¬ v 8 := fun z => rejected (Or.inl z)
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b341 : ¬ v 341 := u3x1 h.g31.c2739 (neg2 b546) b8
  have b62 : ¬ v 62 := u5x0 (d10422 v h) b8 b414 b413 b411
  exact u13x13 (d11703 v h) (neg2 b102) (neg2 b29) b341 (neg2 b546) (neg2 b550) b62 b414 (neg2 b444) b411 b413 (neg2 b509) (neg2 b3) (neg2 b17)

theorem d11712 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ ¬ v 546 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 550 ∨ v 413 ∨ ¬ v 444 ∨ v 411 ∨ ¬ v 509 ∨ ¬ v 3 := by
  apply Classical.byContradiction
  intro rejected
  have b414 : ¬ v 414 := fun z => rejected (Or.inl z)
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b8 : v 8 := u12x0 (d11711 v h) b414 (neg2 b546) (neg2 b29) (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b509) (neg2 b3) (neg2 b17)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  exact u13x13 (d11703 v h) (neg2 b102) (neg2 b29) b341 (neg2 b546) (neg2 b550) b62 b414 (neg2 b444) b411 b413 (neg2 b509) (neg2 b3) (neg2 b17)

theorem d11713 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 29 ∨ ¬ v 102 ∨ ¬ v 550 ∨ v 413 ∨ ¬ v 444 ∨ v 411 ∨ ¬ v 509 ∨ v 4 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b329 : ¬ v 329 := u3x1 h.g31.c2737 (neg2 b546) b4
  have b414 : ¬ v 414 := u2x0 h.g24.c2190 b329
  exact u11x11 (d11712 v h) b414 (neg2 b546) (neg2 b17) (neg2 b29) (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b509) (neg2 b3)

theorem d11714 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 29 ∨ v 414 ∨ ¬ v 102 ∨ ¬ v 550 ∨ v 413 ∨ ¬ v 444 ∨ v 411 ∨ ¬ v 509 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b8 : v 8 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b29 : v 29 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b546 : ¬ v 546 := u11x0 (d11713 v h) (neg2 b29) (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b509) b4 (neg2 b3) (neg2 b17)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b20 : ¬ v 20 := u4x3 h.g2.c171 (neg2 b3) (neg2 b8) (neg2 b17)
  have b341 : ¬ v 341 := u3x1 h.g32.c2780 (neg2 b550) b20
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b476 : ¬ v 476 := u2x0 h.g27.c2425 b62
  have b16 : ¬ v 16 := u10x0 (d11702 v h) (neg2 b102) (neg2 b29) b341 (neg2 b550) b476 (neg2 b444) (neg2 b509) (neg2 b3) (neg2 b17)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b543 : ¬ v 543 := u3x0 h.g31.c2717 (neg2 b382) b16
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b27 : ¬ v 27 := u4x2 h.g2.c211 (neg2 b6) (neg2 b10) (neg2 b29)
  have b481 : v 481 := u4x2 (d9756 v h) b62 b25 b482
  have b36 : ¬ v 36 := u9x8 (d9547 v h) b20 (neg2 b8) (neg2 b5) (neg2 b6) (neg2 b18) b27 (neg2 b2) (neg2 b3)
  have b293 : v 293 := u2x1 h.g28.c2454 (neg2 b481)
  exact u3x3 h.g29.c2564 (neg2 b509) (neg2 b293) b36

theorem d11715 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 550 ∨ ¬ v 542 ∨ ¬ v 2 ∨ ¬ v 18 := by
  apply Classical.byContradiction
  intro rejected
  have b341 : v 341 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b20 : v 20 := u3x2 h.g32.c2780 (neg2 b550) (neg2 b341)
  have b7 : v 7 := u3x2 h.g31.c2698 (neg2 b542) (neg2 b341)
  exact u4x4 h.g0.c37 (neg2 b2) (neg2 b7) (neg2 b18) (neg2 b20)

theorem d11716 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ v 494 ∨ v 482 ∨ v 544 ∨ ¬ v 102 ∨ ¬ v 550 ∨ v 413 ∨ ¬ v 444 ∨ v 411 ∨ ¬ v 373 ∨ ¬ v 379 ∨ ¬ v 509 ∨ ¬ v 3 ∨ ¬ v 85 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b20 : v 20 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b494 : ¬ v 494 := fun z => rejected (Or.inr (Or.inl z))
  have b482 : ¬ v 482 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b544 : ¬ v 544 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b373 : v 373 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b7 : ¬ v 7 := u4x1 h.g0.c37 (neg2 b2) (neg2 b18) (neg2 b20)
  have b8 : ¬ v 8 := u4x1 h.g2.c171 (neg2 b3) (neg2 b17) (neg2 b20)
  have b62 : ¬ v 62 := u3x1 h.g23.c2051 (neg2 b373) b7
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b546 : ¬ v 546 := u11x0 (d11713 v h) (neg2 b29) (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b509) b4 (neg2 b3) (neg2 b17)
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  exact u4x4 (d9756 v h) b62 b25 b481 b482

theorem d11717 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 21 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b379 : v 379 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b493 : ¬ v 493 := u2x0 h.g28.c2488 (neg2 b299)
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b443 : ¬ v 443 := u3x0 h.g26.c2295 (neg2 b379) b21
  have b63 : ¬ v 63 := u5x0 (d9721 v h) (neg2 b379) b9 b397 b398
  have b373 : v 373 := u5x4 (d10306 v h) b9 (neg2 b379) b374 b375
  have b411 : ¬ v 411 := u4x3 h.g40.c3559 (neg2 b69) (neg2 b137) (neg2 b373)
  have b444 : v 444 := u11x0 (d11708 v h) (neg2 b373) b443 b547 b21 (neg2 b353) (neg2 b299) (neg2 b2) (neg2 b18) (neg2 b86) b19
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b550 : v 550 := u7x3 (d10842 v h) b173 (neg2 b299) (neg2 b61) b21 (neg2 b59) b547
  have b102 : v 102 := u14x1 (d11707 v h) (neg2 b61) b63 b21 b347 b252 (neg2 b5) b247 b257 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b341 : ¬ v 341 := u5x0 (d11715 v h) (neg2 b550) (neg2 b542) (neg2 b2) (neg2 b18)
  have b482 : ¬ v 482 := u2x0 h.g28.c2457 b341
  have b494 : ¬ v 494 := u2x0 h.g28.c2490 b341
  have b20 : ¬ v 20 := u17x0 (d11716 v h) b494 b482 b544 (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b373) (neg2 b379) (neg2 b509) (neg2 b3) (neg2 b85) (neg2 b2) (neg2 b18) (neg2 b17)
  have b62 : ¬ v 62 := u3x1 h.g26.c2303 (neg2 b444) b20
  have b378 : v 378 := u2x0 h.g27.c2401 b62
  have b29 : v 29 := u5x4 (d9960 v h) b62 (neg2 b379) b493 b494
  have b546 : ¬ v 546 := u11x0 (d11713 v h) (neg2 b29) (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b509) b4 (neg2 b3) (neg2 b17)
  have b8 : ¬ v 8 := u16x0 (d11714 v h) (neg2 b29) b414 (neg2 b102) (neg2 b550) b413 (neg2 b444) b411 (neg2 b509) (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b85) (neg2 b2) (neg2 b18) (neg2 b17)
  have b543 : ¬ v 543 := u3x0 h.g31.c2714 (neg2 b378) b8
  have b10 : v 10 := u6x0 (d10139 v h) (neg2 b299) b546 b544 b543 (neg2 b85)
  have b293 : ¬ v 293 := u6x1 (d10136 v h) b8 b546 b544 b543 (neg2 b85)
  have b25 : ¬ v 25 := u4x2 h.g2.c200 (neg2 b3) (neg2 b10) (neg2 b29)
  have b481 : ¬ v 481 := u2x0 h.g28.c2454 b293
  exact u4x4 (d9756 v h) b62 b25 b481 b482

theorem d11718 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 21 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 137 ∨ ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 73 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inl z))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b2 : v 2 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b137 : v 137 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b69 : v 69 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b73 : v 73 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
  have b413 : ¬ v 413 := u4x2 h.g41.c3720 (neg2 b137) (neg2 b172) (neg2 b443)
  exact u12x12 (d11696 v h) (neg2 b443) b413 b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)

theorem d11719 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : ¬ v 21 := fun z => rejected (Or.inl z)
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b379 : ¬ v 379 := u5x0 (d11717 v h) b21 (neg2 b509) b173 (neg2 b59)
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b22 : v 22 := u5x0 (d10347 v h) (neg2 b353) b445 b443 b444
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  have b11 : ¬ v 11 := u4x1 h.g0.c39 (neg2 b2) (neg2 b18) (neg2 b22)
  have b380 : ¬ v 380 := u5x1 (d10303 v h) b11 b374 b375 b373
  have b547 : ¬ v 547 := u2x0 h.g31.c2744 b380
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d11720 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ v 164 ∨ v 163 ∨ v 78 ∨ ¬ v 22 ∨ ¬ v 18 ∨ ¬ v 17 ∨ ¬ v 76 := by
  apply Classical.byContradiction
  intro rejected
  have b41 : v 41 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b164 : ¬ v 164 := fun z => rejected (Or.inr (Or.inl z))
  have b163 : ¬ v 163 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b78 : ¬ v 78 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b76 : v 76 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b46 : ¬ v 46 := u4x3 h.g4.c369 (neg2 b17) (neg2 b22) (neg2 b41)
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  exact u2x2 h.g9.c843 (neg2 b162) b46

theorem d11721 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 22 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b574 : ¬ v 574 := u3x0 h.g34.c3038 (neg2 b353) b12
  have b602 : ¬ v 602 := u3x0 h.g37.c3335 (neg2 b353) b12
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b572 : ¬ v 572 := u3x0 h.g34.c3021 (neg2 b63) b10
  have b600 : ¬ v 600 := u3x0 h.g37.c3318 (neg2 b63) b10
  have b411 : v 411 := u5x4 (d10426 v h) (neg2 b63) b10 b414 b413
  have b92 : ¬ v 92 := u6x5 (d10195 v h) b10 (neg2 b299) b574 b572 b571
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b599 : ¬ v 599 := u3x0 h.g37.c3306 (neg2 b376) b4
  have b99 : ¬ v 99 := u6x4 (d10254 v h) b10 (neg2 b299) b602 b600 b599
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b41 : ¬ v 41 := u8x0 (d11720 v h) b164 b163 b78 (neg2 b22) (neg2 b18) (neg2 b17) (neg2 b76)
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b33 : v 33 := u4x3 (d9771 v h) (neg2 b59) b513 b514
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d11722 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b22 : v 22 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b12 : ¬ v 12 := u4x1 h.g2.c173 (neg2 b3) (neg2 b17) (neg2 b22)
  have b414 : ¬ v 414 := u3x0 h.g25.c2195 (neg2 b353) b12
  have b602 : ¬ v 602 := u3x0 h.g37.c3335 (neg2 b353) b12
  have b574 : ¬ v 574 := u3x0 h.g34.c3038 (neg2 b353) b12
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b78 : ¬ v 78 := u3x0 (d8262 v h) b414 b413
  have b63 : ¬ v 63 := u5x0 (d11721 v h) (neg2 b22) (neg2 b509) b173 (neg2 b59)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b599 : ¬ v 599 := u3x0 h.g37.c3309 (neg2 b379) b10
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b99 : ¬ v 99 := u6x4 (d10254 v h) b10 (neg2 b299) b602 b600 b599
  have b92 : ¬ v 92 := u6x5 (d10195 v h) b10 (neg2 b299) b574 b572 b571
  have b159 : ¬ v 159 := u2x0 h.g9.c833 b99
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b41 : ¬ v 41 := u8x0 (d11720 v h) b164 b163 b78 (neg2 b22) (neg2 b18) (neg2 b17) (neg2 b76)
  have b513 : ¬ v 513 := u2x0 h.g29.c2582 b41
  have b33 : v 33 := u4x3 (d9770 v h) b63 b513 b514
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b38 : ¬ v 38 := u4x3 h.g4.c341 (neg2 b17) (neg2 b22) (neg2 b33)
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  exact u2x2 h.g9.c829 (neg2 b157) b38

theorem d11724 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 546 ∨ ¬ v 542 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b365 : v 365 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b16 : v 16 := u3x2 h.g31.c2742 (neg2 b546) (neg2 b365)
  have b15 : v 15 := u3x2 h.g31.c2701 (neg2 b542) (neg2 b365)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11725 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 42 ∨ v 45 ∨ v 34 ∨ ¬ v 287 ∨ v 10 ∨ ¬ v 542 ∨ v 518 ∨ ¬ v 299 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 86 ∨ v 19 ∨ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b42 : ¬ v 42 := fun z => rejected (Or.inr (Or.inl z))
  have b45 : ¬ v 45 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b518 : ¬ v 518 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b376 : ¬ v 376 := u5x1 (d9976 v h) b63 b34 b517 b518
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b615 : ¬ v 615 := u3x0 h.g39.c3473 (neg2 b379) b45
  have b587 : ¬ v 587 := u3x0 h.g36.c3176 (neg2 b379) b45
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b588 : ¬ v 588 := u3x0 h.g36.c3182 (neg2 b60) b42
  have b616 : ¬ v 616 := u3x0 h.g39.c3479 (neg2 b60) b42
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b291 : v 291 := u7x3 (d10024 v h) b19 (neg2 b86) b292 b289 b288 (neg2 b287)
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d11726 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 615 ∨ v 587 ∨ v 289 ∨ v 588 ∨ v 616 ∨ v 379 ∨ ¬ v 287 ∨ ¬ v 542 ∨ ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 172 ∨ v 288 := by
  apply Classical.byContradiction
  intro rejected
  have b546 : v 546 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b615 : ¬ v 615 := fun z => rejected (Or.inr (Or.inl z))
  have b587 : ¬ v 587 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b289 : ¬ v 289 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b588 : ¬ v 588 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b616 : ¬ v 616 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b379 : ¬ v 379 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b287 : v 287 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
  have b172 : v 172 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b288 : ¬ v 288 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b292 : ¬ v 292 := u2x0 h.g16.c1416 b103
  have b291 : v 291 := u8x4 (d10798 v h) (neg2 b172) (neg2 b17) b379 b289 (neg2 b287) b292 b288
  have b96 : v 96 := u2x1 h.g16.c1409 (neg2 b291)
  have b359 : v 359 := u4x0 (d10223 v h) (neg2 b96) b587 b588
  have b14 : v 14 := u3x2 h.g31.c2741 (neg2 b546) (neg2 b359)
  have b13 : v 13 := u3x2 h.g31.c2700 (neg2 b542) (neg2 b359)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d11727 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b445 : v 445 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b288 : ¬ v 288 := u2x0 h.g16.c1380 (neg2 b59)
  have b287 : v 287 := u2x1 h.g26.c2308 (neg2 b445)
  have b414 : ¬ v 414 := u4x2 h.g41.c3724 (neg2 b137) (neg2 b172) (neg2 b445)
  have b35 : v 35 := u3x2 h.g29.c2563 (neg2 b509) (neg2 b287)
  have b33 : ¬ v 33 := u4x2 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b35)
  have b34 : ¬ v 34 := u4x2 h.g1.c92 (neg2 b2) (neg2 b5) (neg2 b35)
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b63 : v 63 := u16x0 (d11725 v h) b42 b45 b34 (neg2 b287) b10 (neg2 b542) b518 (neg2 b299) (neg2 b5) b4 (neg2 b6) (neg2 b85) (neg2 b86) b19 b288
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b379 : ¬ v 379 := u5x1 (d9721 v h) (neg2 b63) b9 b397 b398
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b411 : v 411 := u5x4 (d10426 v h) (neg2 b63) b10 b414 b413
  have b616 : ¬ v 616 := u3x0 h.g39.c3482 (neg2 b63) b45
  have b588 : ¬ v 588 := u3x0 h.g36.c3185 (neg2 b63) b45
  have b82 : ¬ v 82 := u4x0 (d10296 v h) b374 b375 b373
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b289 : ¬ v 289 := u2x0 h.g16.c1394 b82
  have b587 : ¬ v 587 := u4x0 (d11530 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b615 : ¬ v 615 := u3x0 h.g39.c3470 (neg2 b376) b42
  have b546 : ¬ v 546 := u14x0 (d11726 v h) b615 b587 b289 b588 b616 b379 (neg2 b287) (neg2 b542) (neg2 b5) (neg2 b6) (neg2 b17) (neg2 b172) b288
  have b543 : ¬ v 543 := u3x0 h.g31.c2712 (neg2 b376) b4
  exact u6x6 (d10139 v h) b10 (neg2 b299) b546 b544 b543 (neg2 b85)

theorem d11728 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b443 : v 443 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b22 : ¬ v 22 := u4x0 (d11722 v h) (neg2 b509) b173 (neg2 b59)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g26.c2288 (neg2 b443)
  have b81 : ¬ v 81 := u2x1 h.g26.c2289 (neg2 b443)
  have b373 : ¬ v 373 := u4x2 h.g40.c3599 (neg2 b69) (neg2 b172) (neg2 b443)
  have b411 : v 411 := u5x1 (d10503 v h) b413 (neg2 b443) (neg2 b137) (neg2 b172)
  have b380 : ¬ v 380 := u3x1 h.g26.c2296 (neg2 b443) b22
  have b379 : ¬ v 379 := u5x1 (d10306 v h) b9 b374 b375 b373
  have b376 : v 376 := u2x1 h.g24.c2158 (neg2 b411)
  have b543 : ¬ v 543 := u2x0 h.g31.c2703 b380
  have b63 : v 63 := u2x1 h.g29.c2527 b379
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b381 : ¬ v 381 := u7x0 (d11622 v h) (neg2 b376) b373 b374 b375 (neg2 b443) (neg2 b2)
  have b544 : ¬ v 544 := u3x0 h.g31.c2724 (neg2 b63) b10
  have b65 : v 65 := u2x1 h.g33.c2950 b381
  have b24 : ¬ v 24 := u4x2 (d10459 v h) b381 (neg2 b21) (neg2 b172)
  have b13 : v 13 := u9x3 (d11632 v h) b374 b375 b381 (neg2 b443) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b95 : v 95 := u12x0 (d4296 v h) (neg2 b6) (neg2 b3) b252 (neg2 b5) b247 (neg2 b2) (neg2 b18) (neg2 b17) b257 b81 (neg2 b65)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b23 : ¬ v 23 := u4x3 h.g0.c40 (neg2 b2) (neg2 b13) (neg2 b18)
  have b14 : ¬ v 14 := u4x3 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b359 : ¬ v 359 := u3x1 h.g31.c2741 (neg2 b546) b14
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b37 : ¬ v 37 := u8x1 (d11655 v h) (neg2 b20) (neg2 b95) b206 (neg2 b85) (neg2 b3) (neg2 b17) (neg2 b21)
  have b584 : ¬ v 584 := u3x0 h.g36.c3144 (neg2 b63) b37
  exact u6x6 (d10219 v h) b37 (neg2 b299) b586 (neg2 b95) b584 b583

theorem d11729 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 380 ∨ v 414 ∨ v 413 ∨ v 10 ∨ v 375 ∨ v 374 ∨ v 9 ∨ ¬ v 5 ∨ ¬ v 6 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : v 63 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b380 : v 380 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b373 : ¬ v 373 := u3x0 h.g23.c2052 (neg2 b63) b9
  have b411 : v 411 := u5x4 (d10426 v h) (neg2 b63) b10 b414 b413
  have b11 : v 11 := u5x0 (d10303 v h) (neg2 b380) b374 b375 b373
  have b12 : v 12 := u3x2 h.g24.c2170 (neg2 b411) (neg2 b380)
  exact u4x4 h.g0.c16 (neg2 b5) (neg2 b11) (neg2 b6) (neg2 b12)

theorem d11730 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ v 123 ∨ ¬ v 12 ∨ v 614 ∨ ¬ v 102 ∨ ¬ v 444 ∨ ¬ v 21 ∨ v 58 ∨ ¬ v 509 ∨ ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 75 := by
  apply Classical.byContradiction
  intro rejected
  have b16 : v 16 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b123 : ¬ v 123 := fun z => rejected (Or.inr (Or.inl z))
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b58 : ¬ v 58 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b75 : v 75 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b24 : ¬ v 24 := u4x3 h.g2.c175 (neg2 b3) (neg2 b16) (neg2 b17)
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b33 : ¬ v 33 := u4x2 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b37)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b38 : ¬ v 38 := u4x2 h.g3.c251 (neg2 b12) (neg2 b16) (neg2 b40)
  exact u2x2 h.g8.c691 (neg2 b122) b38

theorem d11731 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b12 : v 12 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b22 : ¬ v 22 := u4x0 (d11722 v h) (neg2 b509) b173 (neg2 b59)
  have b445 : ¬ v 445 := u4x0 (d11727 v h) (neg2 b509) b173 (neg2 b59)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b443 : ¬ v 443 := u4x0 (d11728 v h) (neg2 b509) b173 (neg2 b59)
  have b444 : v 444 := u5x4 (d10347 v h) b22 (neg2 b353) b445 b443
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b63 : ¬ v 63 := u10x0 (d11729 v h) (neg2 b380) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b81 : ¬ v 81 := u10x0 (d11709 v h) (neg2 b61) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b124 : ¬ v 124 := u2x0 h.g8.c696 (neg2 b102)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b58 : ¬ v 58 := u3x0 (d9261 v h) b375 b374
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b568 : ¬ v 568 := u3x0 h.g34.c2976 (neg2 b59) b1
  have b567 : ¬ v 567 := u2x0 (d8415 v h) b1
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b11 : ¬ v 11 := u4x1 h.g0.c16 (neg2 b5) (neg2 b6) (neg2 b12)
  have b570 : ¬ v 570 := u3x0 h.g34.c2997 (neg2 b353) b11
  have b91 : ¬ v 91 := u6x5 (d10186 v h) b9 (neg2 b299) b570 b567 b568
  have b123 : ¬ v 123 := u2x0 h.g8.c692 b91
  have b16 : ¬ v 16 := u12x0 (d11730 v h) b123 (neg2 b12) b614 (neg2 b102) (neg2 b444) (neg2 b21) b58 (neg2 b509) (neg2 b3) (neg2 b17) (neg2 b75)
  have b254 : ¬ v 254 := u2x0 h.g14.c1221 b16
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b612 : ¬ v 612 := u2x0 h.g39.c3435 b66
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  have b95 : v 95 := u2x1 h.g14.c1216 (neg2 b253)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b13 : ¬ v 13 := u4x1 h.g0.c17 (neg2 b5) (neg2 b6) (neg2 b14)
  have b33 : ¬ v 33 := u4x2 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b37)
  have b359 : ¬ v 359 := u3x1 h.g31.c2700 (neg2 b542) b13
  have b584 : ¬ v 584 := u3x0 h.g36.c3140 (neg2 b59) b33
  have b122 : v 122 := u6x5 (d9796 v h) b58 (neg2 b75) b124 b33 b123
  have b586 : ¬ v 586 := u2x0 h.g36.c3155 b359
  have b38 : v 38 := u2x1 h.g8.c691 (neg2 b122)
  have b583 : ¬ v 583 := u2x0 (d8439 v h) b33
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b39 : ¬ v 39 := u4x3 h.g3.c250 (neg2 b12) (neg2 b14) (neg2 b38)
  exact u3x3 h.g29.c2566 (neg2 b509) (neg2 b311) b39

theorem d11732 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : v 37 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b22 : ¬ v 22 := u4x0 (d11722 v h) (neg2 b509) b173 (neg2 b59)
  have b445 : ¬ v 445 := u4x0 (d11727 v h) (neg2 b509) b173 (neg2 b59)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b443 : ¬ v 443 := u4x0 (d11728 v h) (neg2 b509) b173 (neg2 b59)
  have b444 : v 444 := u5x4 (d10347 v h) b22 (neg2 b353) b445 b443
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b63 : ¬ v 63 := u10x0 (d11729 v h) (neg2 b380) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b572 : ¬ v 572 := u3x0 h.g34.c3018 (neg2 b60) b4
  have b571 : ¬ v 571 := u5x0 (d8258 v h) b413 b414 b4 b10
  have b12 : ¬ v 12 := u4x0 (d11731 v h) (neg2 b509) b173 (neg2 b59)
  have b574 : ¬ v 574 := u3x0 h.g34.c3038 (neg2 b353) b12
  have b92 : ¬ v 92 := u6x5 (d10195 v h) b10 (neg2 b299) b574 b572 b571
  have b163 : ¬ v 163 := u2x0 h.g9.c844 b92
  have b158 : ¬ v 158 := u2x0 h.g9.c830 b92
  have b600 : ¬ v 600 := u3x0 h.g37.c3315 (neg2 b60) b4
  have b599 : ¬ v 599 := u3x0 h.g37.c3309 (neg2 b379) b10
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b602 : ¬ v 602 := u2x0 h.g37.c3329 b365
  have b99 : ¬ v 99 := u6x4 (d10254 v h) b10 (neg2 b299) b602 b600 b599
  have b164 : ¬ v 164 := u2x0 h.g9.c847 b99
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b81 : ¬ v 81 := u10x0 (d11709 v h) (neg2 b61) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b159 : ¬ v 159 := u2x0 h.g9.c834 (neg2 b102)
  have b78 : ¬ v 78 := u4x3 (d6880 v h) (neg2 b137) (neg2 b172) (neg2 b444)
  have b518 : ¬ v 518 := u2x0 h.g30.c2594 b347
  have b514 : ¬ v 514 := u2x0 h.g29.c2583 b347
  have b267 : ¬ v 267 := u2x0 h.g14.c1255 b88
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b76 : v 76 := u2x0 h.g14.c1280 (neg2 b59)
  have b33 : ¬ v 33 := u4x2 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b37)
  have b34 : ¬ v 34 := u4x2 h.g4.c346 (neg2 b18) (neg2 b21) (neg2 b37)
  have b612 : ¬ v 612 := u3x0 h.g39.c3437 (neg2 b59) b33
  have b513 : v 513 := u4x1 (d9771 v h) (neg2 b59) b514 b33
  have b157 : v 157 := u6x4 (d9820 v h) b78 (neg2 b75) b158 b159 b34
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b41 : v 41 := u2x1 h.g29.c2582 (neg2 b513)
  have b38 : v 38 := u2x1 h.g9.c829 (neg2 b157)
  have b40 : v 40 := u3x2 h.g29.c2567 (neg2 b509) (neg2 b317)
  have b45 : ¬ v 45 := u4x3 h.g4.c368 (neg2 b17) (neg2 b21) (neg2 b41)
  have b43 : ¬ v 43 := u4x3 h.g3.c254 (neg2 b3) (neg2 b6) (neg2 b41)
  have b42 : ¬ v 42 := u4x3 h.g4.c365 (neg2 b17) (neg2 b18) (neg2 b41)
  have b615 : ¬ v 615 := u3x0 h.g39.c3473 (neg2 b379) b45
  have b616 : ¬ v 616 := u3x0 h.g39.c3480 (neg2 b61) b43
  have b517 : ¬ v 517 := u2x0 h.g29.c2593 b42
  have b162 : v 162 := u6x3 (d9824 v h) b78 (neg2 b76) b163 b42 b164
  have b103 : ¬ v 103 := u4x1 (d10279 v h) b365 b615 b616
  have b376 : ¬ v 376 := u5x1 (d9977 v h) (neg2 b60) b34 b517 b518
  have b46 : v 46 := u2x1 h.g9.c843 (neg2 b162)
  have b304 : ¬ v 304 := u2x0 h.g17.c1506 b103
  have b82 : ¬ v 82 := u2x1 h.g24.c2155 b376
  have b48 : ¬ v 48 := u4x3 h.g6.c531 (neg2 b38) (neg2 b40) (neg2 b46)
  have b301 : ¬ v 301 := u2x0 h.g17.c1484 b82
  have b269 : ¬ v 269 := u2x0 h.g14.c1263 b48
  have b303 : v 303 := u6x4 (d10035 v h) b89 (neg2 b299) b301 b300 b304
  have b268 : v 268 := u6x2 (d9896 v h) b81 (neg2 b76) b267 b45 b269
  have b96 : v 96 := u2x1 h.g17.c1499 (neg2 b303)
  exact u2x2 h.g14.c1259 (neg2 b268) (neg2 b96)

theorem d11733 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b509 : v 509 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b299 : v 299 := u2x1 h.g29.c2560 (neg2 b509)
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b9 : ¬ v 9 := u4x0 (d11704 v h) (neg2 b509) b173 (neg2 b59)
  have b374 : ¬ v 374 := u3x0 h.g23.c2060 (neg2 b299) b9
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b353 : v 353 := u2x1 h.g31.c2694 (neg2 b542)
  have b323 : ¬ v 323 := u3x1 h.g31.c2695 (neg2 b542) b1
  have b375 : ¬ v 375 := u2x0 h.g23.c2064 b323
  have b21 : v 21 := u4x0 (d11719 v h) (neg2 b509) b173 (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b413 : ¬ v 413 := u3x0 h.g24.c2186 (neg2 b299) b10
  have b22 : ¬ v 22 := u4x0 (d11722 v h) (neg2 b509) b173 (neg2 b59)
  have b445 : ¬ v 445 := u4x0 (d11727 v h) (neg2 b509) b173 (neg2 b59)
  have b443 : ¬ v 443 := u4x0 (d11728 v h) (neg2 b509) b173 (neg2 b59)
  have b444 : v 444 := u5x4 (d10347 v h) b22 (neg2 b353) b445 b443
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b544 : ¬ v 544 := u2x0 h.g31.c2718 b64
  have b63 : ¬ v 63 := u10x0 (d11729 v h) (neg2 b380) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b81 : ¬ v 81 := u10x0 (d11709 v h) (neg2 b61) b63 b347 (neg2 b5) (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17)
  have b411 : ¬ v 411 := u3x0 h.g24.c2169 (neg2 b379) b10
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b60 : v 60 := u4x0 (d10417 v h) b414 b413 b411
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b365 : ¬ v 365 := u5x0 (d11724 v h) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b37 : ¬ v 37 := u4x0 (d11732 v h) (neg2 b509) b173 (neg2 b59)
  have b612 : v 612 := u5x3 (d10275 v h) b37 (neg2 b299) b614 (neg2 b102)
  have b34 : v 34 := u3x2 h.g39.c3438 (neg2 b612) (neg2 b60)
  have b33 : v 33 := u3x2 h.g39.c3437 (neg2 b612) (neg2 b59)
  exact u4x4 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33) (neg2 b34)

theorem d11734 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 34 ∨ v 37 ∨ v 347 ∨ v 509 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b612 : v 612 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b34 : ¬ v 34 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
  have b60 : ¬ v 60 := u3x1 h.g39.c3438 (neg2 b612) b34
  have b63 : ¬ v 63 := u3x1 h.g39.c3441 (neg2 b612) b37
  have b376 : v 376 := u2x0 h.g24.c2149 b60
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b507 : ¬ v 507 := u4x0 (d11452 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d11735 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 347 ∨ v 509 := by
  apply Classical.byContradiction
  intro rejected
  have b301 : v 301 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr z))
  have b82 : v 82 := u2x1 h.g17.c1484 (neg2 b301)
  have b63 : ¬ v 63 := u2x1 h.g17.c1485 (neg2 b301)
  have b507 : ¬ v 507 := u2x0 h.g29.c2542 (neg2 b82)
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d11736 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 612 ∨ v 35 ∨ v 37 ∨ v 81 ∨ ¬ v 542 ∨ v 10 ∨ v 9 ∨ v 347 ∨ ¬ v 299 ∨ v 509 ∨ v 88 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b63 : ¬ v 63 := fun z => rejected (Or.inl z)
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b379 : v 379 := u2x0 h.g29.c2527 b63
  have b508 : ¬ v 508 := u2x0 h.g29.c2551 b63
  have b543 : ¬ v 543 := u3x0 h.g31.c2715 (neg2 b379) b10
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b376 : ¬ v 376 := u4x2 (d11452 v h) (neg2 b507) (neg2 b18) (neg2 b17)
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b60 : v 60 := u2x1 h.g24.c2149 b376
  have b102 : v 102 := u8x0 (d6175 v h) b88 b81 (neg2 b61) (neg2 b6) b10 b9 (neg2 b5)
  have b544 : ¬ v 544 := u3x0 h.g31.c2721 (neg2 b60) b4
  have b614 : v 614 := u5x2 (d10275 v h) b37 (neg2 b299) b612 (neg2 b102)
  have b546 : v 546 := u6x2 (d10139 v h) b10 (neg2 b299) b544 b543 (neg2 b85)
  have b365 : v 365 := u2x1 h.g39.c3452 (neg2 b614)
  exact u5x5 (d11724 v h) (neg2 b365) (neg2 b546) (neg2 b542) (neg2 b5) (neg2 b6)

theorem d11737 (v : Nat → Prop) (h : Inputs v) : v 102 ∨ v 81 ∨ ¬ v 21 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b102 : ¬ v 102 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b249 : ¬ v 249 := u2x0 h.g13.c1205 b102
  have b254 : ¬ v 254 := u2x0 h.g14.c1219 b102
  have b248 : v 248 := u6x2 (d9880 v h) b81 (neg2 b57) b249 b9 b247
  have b253 : v 253 := u6x5 (d9884 v h) b81 (neg2 b72) b254 b10 b252
  have b13 : v 13 := u2x1 h.g13.c1204 (neg2 b248)
  have b14 : v 14 := u2x1 h.g14.c1218 (neg2 b253)
  exact u4x4 h.g0.c17 (neg2 b5) (neg2 b13) (neg2 b6) (neg2 b14)

theorem d11738 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 81 ∨ ¬ v 21 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b95 : ¬ v 95 := fun z => rejected (Or.inl z)
  have b81 : ¬ v 81 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b57 : v 57 := u2x0 h.g6.c590 (neg2 b59)
  have b248 : ¬ v 248 := u2x0 h.g13.c1202 b95
  have b253 : ¬ v 253 := u2x0 h.g14.c1216 b95
  have b249 : v 249 := u6x3 (d9880 v h) b81 (neg2 b57) b248 b9 b247
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  have b15 : v 15 := u2x1 h.g13.c1207 (neg2 b249)
  have b16 : v 16 := u2x1 h.g14.c1221 (neg2 b254)
  exact u4x4 h.g0.c18 (neg2 b5) (neg2 b15) (neg2 b6) (neg2 b16)

theorem d11739 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ ¬ v 95 ∨ ¬ v 102 ∨ v 301 ∨ ¬ v 299 ∨ v 89 ∨ v 300 := by
  apply Classical.byContradiction
  intro rejected
  have b37 : ¬ v 37 := fun z => rejected (Or.inl z)
  have b95 : v 95 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b102 : v 102 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b301 : ¬ v 301 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b89 : ¬ v 89 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b300 : ¬ v 300 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b304 : ¬ v 304 := u3x0 h.g17.c1511 (neg2 b102) b37
  have b303 : ¬ v 303 := u3x0 h.g17.c1504 (neg2 b95) b37
  exact u6x6 (d10035 v h) b89 (neg2 b299) b301 b300 b303 b304

theorem d11740 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 347 ∨ v 509 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b33 : ¬ v 33 := fun z => rejected (Or.inl z)
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inl z))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b507 : ¬ v 507 := u2x0 (d8437 v h) b33
  have b508 : ¬ v 508 := u3x0 h.g29.c2553 (neg2 b59) b33
  exact u4x4 (d10119 v h) b347 b509 b508 b507

theorem d11741 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 612 ∨ v 37 ∨ v 398 ∨ ¬ v 542 ∨ v 10 ∨ v 9 ∨ v 35 ∨ v 347 ∨ ¬ v 299 ∨ v 509 ∨ v 88 ∨ ¬ v 5 ∨ v 4 ∨ ¬ v 6 ∨ ¬ v 85 ∨ ¬ v 18 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inl z))
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b398 : ¬ v 398 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b542 : v 542 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b10 : ¬ v 10 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b9 : ¬ v 9 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b347 : ¬ v 347 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b509 : ¬ v 509 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b88 : ¬ v 88 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
  have b5 : v 5 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b4 : ¬ v 4 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
  have b6 : v 6 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
  have b85 : v 85 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
  have b18 : v 18 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
  have b397 : ¬ v 397 := u2x0 h.g23.c2110 (neg2 b299)
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b63 : ¬ v 63 := u5x0 (d9721 v h) (neg2 b379) b9 b397 b398
  exact u18x18 (d11736 v h) b63 b612 b35 b37 b81 (neg2 b542) b10 b9 b347 (neg2 b299) b509 b88 (neg2 b5) b4 (neg2 b6) (neg2 b85) (neg2 b18) (neg2 b17)

theorem d11742 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 299 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr z))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b301 : ¬ v 301 := u3x0 (d11735 v h) b347 b509
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b88 : ¬ v 88 := u5x0 (d5685 v h) (neg2 b137) (neg2 b172) (neg2 b5) (neg2 b2)
  have b89 : ¬ v 89 := u5x0 (d11592 v h) (neg2 b137) (neg2 b69) (neg2 b18) (neg2 b17)
  have b4 : ¬ v 4 := u4x1 h.g2.c169 (neg2 b3) (neg2 b17) (neg2 b18)
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b300 : ¬ v 300 := u2x0 h.g17.c1470 (neg2 b59)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b323 : ¬ v 323 := u9x3 (d10598 v h) (neg2 b2) b539 b540 (neg2 b84) (neg2 b17) (neg2 b21) (neg2 b299) (neg2 b18)
  have b542 : v 542 := u6x2 (d10133 v h) b9 (neg2 b299) b540 b539 (neg2 b84)
  have b398 : ¬ v 398 := u2x0 h.g24.c2112 b323
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b612 : ¬ v 612 := u7x0 (d11734 v h) b34 b37 b347 b509 (neg2 b18) (neg2 b17)
  have b507 : ¬ v 507 := u18x0 (d11741 v h) b612 b37 b398 (neg2 b542) b10 b9 b35 b347 (neg2 b299) b509 b88 (neg2 b5) b4 (neg2 b6) (neg2 b85) (neg2 b18) (neg2 b17)
  have b508 : v 508 := u4x2 (d10119 v h) b347 b509 b507
  have b81 : ¬ v 81 := u2x1 h.g29.c2552 (neg2 b508)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  exact u7x7 (d11739 v h) b37 (neg2 b95) (neg2 b102) b301 (neg2 b299) b89 b300

theorem d11743 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 443 ∨ v 21 ∨ v 35 ∨ ¬ v 299 ∨ ¬ v 86 ∨ v 19 := by
  apply Classical.byContradiction
  intro rejected
  have b508 : v 508 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b443 : ¬ v 443 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : ¬ v 21 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b35 : ¬ v 35 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b86 : v 86 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b19 : ¬ v 19 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b63 : v 63 := u2x1 h.g29.c2551 (neg2 b508)
  have b61 : ¬ v 61 := u3x1 h.g29.c2555 (neg2 b508) b35
  have b444 : ¬ v 444 := u3x0 h.g26.c2304 (neg2 b63) b21
  have b548 : ¬ v 548 := u3x0 h.g32.c2765 (neg2 b63) b21
  have b377 : v 377 := u2x0 h.g26.c2275 b61
  have b335 : v 335 := u4x0 (d10342 v h) b445 b443 b444
  have b547 : ¬ v 547 := u3x0 h.g31.c2754 (neg2 b377) b19
  have b550 : ¬ v 550 := u3x0 h.g32.c2779 (neg2 b335) b19
  exact u6x6 (d10150 v h) b21 (neg2 b299) (neg2 b86) b548 b547 b550

theorem d11744 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ v 413 ∨ v 414 ∨ v 411 ∨ ¬ v 507 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b24 : v 24 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inl z))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b16 : ¬ v 16 := u4x1 h.g2.c175 (neg2 b3) (neg2 b17) (neg2 b24)
  have b40 : ¬ v 40 := u4x3 h.g4.c343 (neg2 b17) (neg2 b24) (neg2 b33)
  have b66 : ¬ v 66 := u5x0 (d10421 v h) b16 b414 b413 b411
  have b382 : ¬ v 382 := u3x1 h.g29.c2550 (neg2 b507) b40
  exact u2x2 h.g37.c3247 b382 b66

theorem d11745 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b299 : v 299 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inl z))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr z)))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b85 : v 85 := u2x1 h.g8.c760 (neg2 b137)
  have b252 : ¬ v 252 := u2x0 h.g14.c1214 (neg2 b85)
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b247 : ¬ v 247 := u2x0 h.g13.c1200 (neg2 b84)
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b19 : ¬ v 19 := u3x2 (d9181 v h) b173 (neg2 b59)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b72 : v 72 := u2x0 h.g8.c728 (neg2 b59)
  have b347 : ¬ v 347 := u9x0 (d11690 v h) (neg2 b299) b540 b539 (neg2 b2) (neg2 b84) (neg2 b18) (neg2 b86) b19
  have b33 : v 33 := u4x0 (d11740 v h) b347 b509 (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b21 : ¬ v 21 := u4x0 (d11742 v h) (neg2 b299) b173 (neg2 b59)
  have b445 : ¬ v 445 := u3x0 h.g26.c2312 (neg2 b299) b21
  have b443 : ¬ v 443 := u11x0 (d11718 v h) b21 (neg2 b3) (neg2 b6) (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b137) (neg2 b69) (neg2 b172) (neg2 b73)
  have b508 : ¬ v 508 := u7x0 (d11743 v h) b443 b21 b35 (neg2 b299) (neg2 b86) b19
  have b507 : v 507 := u4x3 (d10119 v h) b347 b509 b508
  have b379 : v 379 := u2x1 h.g29.c2536 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b377 : ¬ v 377 := u3x1 h.g29.c2546 (neg2 b507) b35
  have b376 : ¬ v 376 := u4x2 (d11452 v h) (neg2 b507) (neg2 b18) (neg2 b17)
  have b547 : ¬ v 547 := u3x0 h.g32.c2756 (neg2 b379) b21
  have b61 : v 61 := u2x1 h.g26.c2275 b377
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b550 : v 550 := u7x3 (d10842 v h) b173 (neg2 b299) (neg2 b61) b21 (neg2 b59) b547
  have b102 : v 102 := u13x0 (d9005 v h) b81 b21 (neg2 b2) (neg2 b18) (neg2 b17) (neg2 b5) b252 b247 b257 (neg2 b6) (neg2 b61) (neg2 b3)
  have b335 : ¬ v 335 := u3x1 h.g32.c2779 (neg2 b550) b19
  have b444 : v 444 := u4x3 (d10342 v h) b335 b445 b443
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b24 : ¬ v 24 := u8x0 (d11744 v h) b413 b414 b411 (neg2 b507) (neg2 b33) (neg2 b3) (neg2 b17)
  have b612 : ¬ v 612 := u3x0 h.g39.c3439 (neg2 b61) b35
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b365 : ¬ v 365 := u3x1 h.g32.c2783 (neg2 b550) b24
  have b66 : ¬ v 66 := u3x1 h.g26.c2307 (neg2 b444) b24
  have b258 : v 258 := u6x5 (d9888 v h) b81 (neg2 b73) b259 b21 b257
  have b614 : ¬ v 614 := u2x0 h.g39.c3452 b365
  have b382 : v 382 := u2x0 h.g37.c3247 b66
  have b23 : v 23 := u2x1 h.g14.c1232 (neg2 b258)
  have b37 : v 37 := u5x0 (d10275 v h) (neg2 b299) b614 b612 (neg2 b102)
  have b40 : v 40 := u3x2 h.g29.c2550 (neg2 b507) (neg2 b382)
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b10 : ¬ v 10 := u4x1 h.g2.c228 (neg2 b3) (neg2 b33) (neg2 b37)
  have b16 : ¬ v 16 := u4x1 h.g2.c231 (neg2 b3) (neg2 b33) (neg2 b40)
  have b253 : ¬ v 253 := u2x0 h.g14.c1218 b14
  have b254 : v 254 := u6x2 (d9884 v h) b81 (neg2 b72) b10 b252 b253
  exact u2x2 h.g14.c1221 (neg2 b254) b16

theorem d11746 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ v 411 ∨ ¬ v 507 ∨ v 413 ∨ v 414 ∨ ¬ v 33 ∨ ¬ v 3 ∨ ¬ v 17 := by
  apply Classical.byContradiction
  intro rejected
  have b23 : v 23 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b411 : ¬ v 411 := fun z => rejected (Or.inr (Or.inl z))
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b3 : v 3 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b17 : v 17 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
  have b14 : ¬ v 14 := u4x1 h.g2.c174 (neg2 b3) (neg2 b17) (neg2 b23)
  have b39 : ¬ v 39 := u4x3 h.g4.c342 (neg2 b17) (neg2 b23) (neg2 b33)
  have b65 : ¬ v 65 := u5x0 (d10420 v h) b14 b414 b413 b411
  have b381 : ¬ v 381 := u3x1 h.g29.c2549 (neg2 b507) b39
  exact u2x2 h.g33.c2950 b381 b65

theorem d11747 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 444 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b507 : v 507 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr z)))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b86 : v 86 := u2x1 h.g10.c898 (neg2 b172)
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b207 : ¬ v 207 := u5x0 (d4297 v h) (neg2 b2) (neg2 b18) (neg2 b84) (neg2 b86)
  have b257 : ¬ v 257 := u2x0 h.g14.c1228 (neg2 b86)
  have b222 : ¬ v 222 := u2x0 h.g12.c1090 (neg2 b86)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b206 : ¬ v 206 := u2x0 (d11681 v h) (neg2 b75)
  have b73 : v 73 := u2x0 h.g10.c866 (neg2 b59)
  have b80 : ¬ v 80 := u2x1 h.g29.c2540 (neg2 b507)
  have b81 : ¬ v 81 := u2x1 h.g29.c2541 (neg2 b507)
  have b376 : ¬ v 376 := u4x2 (d11452 v h) (neg2 b507) (neg2 b18) (neg2 b17)
  have b411 : ¬ v 411 := u2x0 h.g24.c2158 b376
  have b24 : ¬ v 24 := u8x0 (d11744 v h) b413 b414 b411 (neg2 b507) (neg2 b33) (neg2 b3) (neg2 b17)
  have b224 : ¬ v 224 := u2x0 h.g12.c1097 b24
  have b259 : ¬ v 259 := u2x0 h.g14.c1235 b24
  have b23 : ¬ v 23 := u8x0 (d11746 v h) b411 (neg2 b507) b413 b414 (neg2 b33) (neg2 b3) (neg2 b17)
  have b223 : ¬ v 223 := u2x0 h.g12.c1094 b23
  have b258 : ¬ v 258 := u2x0 h.g14.c1232 b23
  have b20 : v 20 := u6x4 (d9864 v h) b80 (neg2 b73) b224 b223 b222
  have b21 : v 21 := u6x3 (d9888 v h) b81 (neg2 b73) b259 b257 b258
  have b36 : ¬ v 36 := u4x3 h.g4.c339 (neg2 b17) (neg2 b20) (neg2 b33)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b208 : v 208 := u4x1 (d10313 v h) b36 b207 b206
  exact u3x3 h.g12.c1047 (neg2 b208) (neg2 b95) b36

theorem d11748 (v : Nat → Prop) (h : Inputs v) : v 376 ∨ v 37 ∨ ¬ v 21 ∨ ¬ v 347 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b376 : ¬ v 376 := fun z => rejected (Or.inl z)
  have b37 : ¬ v 37 := fun z => rejected (Or.inr (Or.inl z))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b83 : ¬ v 83 := u2x1 h.g24.c2156 b376
  have b81 : ¬ v 81 := u2x1 h.g24.c2154 b376
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d11749 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 444 ∨ ¬ v 33 ∨ v 508 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b550 : v 550 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b444 : v 444 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b508 : ¬ v 508 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
  have b509 : ¬ v 509 := u3x0 (d11733 v h) b173 (neg2 b59)
  have b507 : ¬ v 507 := u5x0 (d11747 v h) (neg2 b444) (neg2 b33) b173 (neg2 b59)
  have b347 : v 347 := u4x0 (d10119 v h) b509 b508 b507
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b413 : ¬ v 413 := u4x2 h.g41.c3722 (neg2 b137) (neg2 b172) (neg2 b444)
  have b414 : ¬ v 414 := u4x2 h.g41.c3723 (neg2 b137) (neg2 b172) (neg2 b444)
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b374 : ¬ v 374 := u4x2 h.g40.c3602 (neg2 b69) (neg2 b172) (neg2 b444)
  have b375 : ¬ v 375 := u4x2 h.g40.c3603 (neg2 b69) (neg2 b172) (neg2 b444)
  have b61 : v 61 := u2x1 h.g26.c2299 (neg2 b444)
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b90 : ¬ v 90 := u5x0 (d11611 v h) (neg2 b69) (neg2 b137) (neg2 b17) (neg2 b18)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b348 : ¬ v 348 := u2x0 h.g21.c1842 (neg2 b59)
  have b353 : v 353 := u2x1 h.g32.c2776 (neg2 b550)
  have b38 : v 38 := u5x0 (d10120 v h) (neg2 b353) b509 b508 b507
  have b21 : v 21 := u3x2 h.g32.c2781 (neg2 b550) (neg2 b347)
  have b22 : ¬ v 22 := u4x1 h.g4.c341 (neg2 b17) (neg2 b33) (neg2 b38)
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b64 : ¬ v 64 := u3x1 h.g26.c2305 (neg2 b444) b22
  have b380 : v 380 := u2x0 h.g30.c2653 b64
  have b63 : ¬ v 63 := u10x0 (d11729 v h) (neg2 b380) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b376 : v 376 := u6x0 (d11748 v h) b37 (neg2 b21) (neg2 b347) b173 (neg2 b59)
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  have b51 : ¬ v 51 := u4x3 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50)
  have b522 : ¬ v 522 := u2x0 h.g30.c2607 b51
  have b377 : ¬ v 377 := u5x1 (d9981 v h) (neg2 b61) b35 b522 b521
  have b81 : ¬ v 81 := u2x1 h.g26.c2280 b377
  have b83 : ¬ v 83 := u2x1 h.g26.c2282 b377
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b349 : ¬ v 349 := u2x0 h.g21.c1856 b83
  have b352 : ¬ v 352 := u3x0 h.g21.c1883 (neg2 b102) b37
  have b351 : ¬ v 351 := u3x0 h.g21.c1876 (neg2 b95) b37
  exact u6x6 (d10091 v h) b90 b352 (neg2 b347) b349 b351 b348

theorem d11750 (v : Nat → Prop) (h : Inputs v) : v 81 ∨ v 614 ∨ v 586 ∨ v 542 ∨ ¬ v 21 ∨ v 583 ∨ v 584 ∨ v 612 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b81 : ¬ v 81 := fun z => rejected (Or.inl z)
  have b614 : ¬ v 614 := fun z => rejected (Or.inr (Or.inl z))
  have b586 : ¬ v 586 := fun z => rejected (Or.inr (Or.inr (Or.inl z)))
  have b542 : ¬ v 542 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b583 : ¬ v 583 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b1 : ¬ v 1 := u3x0 (d9461 v h) (neg2 b59) (neg2 b172)
  have b540 : ¬ v 540 := u3x0 h.g31.c2679 (neg2 b59) b1
  have b539 : ¬ v 539 := u2x0 (d8414 v h) b1
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b102 : v 102 := u5x0 (d11737 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b95 : v 95 := u5x0 (d11738 v h) b81 (neg2 b21) b173 (neg2 b59)
  have b317 : v 317 := u4x0 (d10271 v h) b614 b612 (neg2 b102)
  have b311 : v 311 := u5x0 (d10215 v h) b586 (neg2 b95) b584 b583
  have b40 : v 40 := u6x0 (d10222 v h) (neg2 b317) b586 (neg2 b95) b584 b583
  have b15 : v 15 := u6x0 (d10134 v h) (neg2 b317) b542 b540 b539 (neg2 b84)
  have b39 : v 39 := u5x0 (d10277 v h) (neg2 b311) b614 b612 (neg2 b102)
  have b13 : v 13 := u6x0 (d10131 v h) (neg2 b311) b542 b540 b539 (neg2 b84)
  exact u4x4 h.g1.c112 (neg2 b13) (neg2 b15) (neg2 b39) (neg2 b40)

theorem d11751 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 376 ∨ ¬ v 347 ∨ v 584 ∨ v 612 ∨ v 413 ∨ v 414 ∨ v 374 ∨ v 375 ∨ ¬ v 33 ∨ v 173 ∨ ¬ v 59 := by
  apply Classical.byContradiction
  intro rejected
  have b21 : v 21 := Classical.byContradiction (fun z => rejected (Or.inl z))
  have b376 : v 376 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inl z)))
  have b347 : v 347 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inl z))))
  have b584 : ¬ v 584 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inl z))))
  have b612 : ¬ v 612 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
  have b413 : ¬ v 413 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
  have b414 : ¬ v 414 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
  have b374 : ¬ v 374 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
  have b375 : ¬ v 375 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
  have b33 : v 33 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b173 : ¬ v 173 := fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
  have b59 : v 59 := Classical.byContradiction (fun z => rejected (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
  have b75 : v 75 := u2x0 h.g13.c1142 (neg2 b59)
  have b172 : v 172 := u3x1 (d10334 v h) (neg2 b75) b173
  have b17 : v 17 := u3x2 (d4710 v h) (neg2 b172) (neg2 b59)
  have b18 : v 18 := u3x2 (d6450 v h) (neg2 b59) (neg2 b172)
  have b583 : ¬ v 583 := u4x0 (d11533 v h) (neg2 b18) (neg2 b376) (neg2 b17)
  have b138 : ¬ v 138 := u2x0 (d10448 v h) b173
  have b137 : v 137 := u3x1 (d10455 v h) (neg2 b59) b138
  have b6 : v 6 := u3x0 (d9424 v h) b173 (neg2 b137)
  have b3 : v 3 := u3x1 (d7336 v h) (neg2 b137) (neg2 b59)
  have b35 : ¬ v 35 := u4x3 h.g2.c226 (neg2 b3) (neg2 b6) (neg2 b33)
  have b34 : ¬ v 34 := u4x3 h.g4.c337 (neg2 b17) (neg2 b18) (neg2 b33)
  have b299 : ¬ v 299 := u3x0 (d11745 v h) b173 (neg2 b59)
  have b521 : ¬ v 521 := u2x0 h.g30.c2602 b299
  have b517 : ¬ v 517 := u2x0 h.g29.c2591 b299
  have b70 : ¬ v 70 := u2x0 (d9090 v h) b173
  have b69 : v 69 := u3x1 (d10458 v h) (neg2 b59) b70
  have b84 : v 84 := u2x1 h.g7.c622 (neg2 b69)
  have b5 : v 5 := u3x2 h.g10.c899 (neg2 b172) (neg2 b84)
  have b2 : v 2 := u3x2 (d11352 v h) (neg2 b69) b138
  have b9 : ¬ v 9 := u4x1 h.g0.c38 (neg2 b2) (neg2 b18) (neg2 b21)
  have b10 : ¬ v 10 := u4x1 h.g2.c172 (neg2 b3) (neg2 b17) (neg2 b21)
  have b37 : ¬ v 37 := u4x3 h.g4.c340 (neg2 b17) (neg2 b21) (neg2 b33)
  have b542 : ¬ v 542 := u3x0 h.g31.c2699 (neg2 b347) b9
  have b586 : ¬ v 586 := u3x0 h.g36.c3160 (neg2 b347) b37
  have b614 : ¬ v 614 := u3x0 h.g39.c3457 (neg2 b347) b37
  have b81 : v 81 := u10x0 (d11750 v h) b614 b586 b542 (neg2 b21) b583 b584 b612 b173 (neg2 b59)
  have b380 : v 380 := u2x0 h.g30.c2658 (neg2 b81)
  have b377 : v 377 := u2x0 h.g26.c2280 (neg2 b81)
  have b63 : ¬ v 63 := u10x0 (d11729 v h) (neg2 b380) b414 b413 b10 b375 b374 b9 (neg2 b5) (neg2 b6)
  have b522 : v 522 := u5x3 (d9980 v h) b63 (neg2 b377) b35 b521
  have b518 : v 518 := u5x4 (d9976 v h) b63 (neg2 b376) b34 b517
  have b51 : v 51 := u2x1 h.g30.c2607 (neg2 b522)
  have b50 : v 50 := u2x1 h.g30.c2596 (neg2 b518)
  exact u4x4 h.g1.c148 (neg2 b2) (neg2 b5) (neg2 b50) (neg2 b51)

end Cached8101.AsymSevenEight
